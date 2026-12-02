// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A Yul `break` leaves the innermost `for` loop: it skips the rest of that iteration, the loop's
// `post` block and every later iteration, then execution continues after the loop. These
// functions pin the parts a naive lowering gets wrong: a state update before the break staying
// while the statements after it are skipped, the post block not running, a nested loop's break
// leaving only the inner loop, and a break inside a switch arm or an `if` body. `stored` is the
// only state variable.
contract YulBreakOneSlot {
    uint256 internal stored;

    /// `break` on an exact counter value: the iterations before it run and later ones do not.
    function stopAt(uint256 n, uint256 limit) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                if eq(i, limit) { break }
                r := add(r, i)
            }
        }
    }

    /// A storage update before the break holds, the one after it is skipped, and no later
    /// iteration runs: `stored` counts `1` for the breaking iteration and `100` for each
    /// iteration that fell through.
    function stopAfterStore(uint256 n, uint256 limit) external returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                sstore(0, add(sload(0), 1))
                if eq(i, limit) { break }
                sstore(0, add(sload(0), 100))
            }
        }
        return stored;
    }

    /// The post block must not run after a break: it adds `10` per iteration and the body breaks
    /// on the second one.
    function postSkipped(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                r := add(r, 1)
                if eq(i, 1) { break }
            }
        }
    }

    /// A break in the inner loop leaves only that loop: the outer loop still runs every
    /// iteration and adds `100` after each.
    function nestedInner(uint256 n, uint256 m, uint256 limit) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                for { let j := 0 } lt(j, m) { j := add(j, 1) } {
                    if eq(j, limit) { break }
                    r := add(r, 1)
                }
                r := add(r, 100)
            }
        }
    }

    /// A break in the outer loop leaves both loops from inside the inner one's body.
    function nestedOuter(uint256 n, uint256 m, uint256 limit) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                for { let j := 0 } lt(j, m) { j := add(j, 1) } {
                    if eq(i, limit) { break }
                    r := add(r, 1)
                }
                if eq(i, limit) { break }
                r := add(r, 100)
            }
        }
    }

    /// A break inside a switch arm skips the rest of the arm and of the body, but a later case
    /// arm that does not match keeps running on its own.
    function inSwitch(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                switch i
                case 2 { break }
                default { r := add(r, 1) }
                r := add(r, 10)
            }
        }
    }

    /// A break below an `if` inside an `if`: only the innermost statement may jump, but the whole
    /// body after it is skipped.
    function inNestedIf(uint256 n, uint256 limit) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                if lt(i, add(limit, 1)) {
                    if eq(i, limit) { break }
                    r := add(r, 1)
                }
                r := add(r, 10)
            }
        }
    }

    /// A break on the first iteration whenever `limit` is zero: one body statement runs, the post
    /// block does not, and a loop that never runs does not reach the break at all.
    function firstIteration(uint256 n, uint256 limit) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 100) } {
                r := add(r, 1)
                if iszero(limit) { break }
            }
        }
    }

    /// A break the loop never reaches: the loop runs to its condition and the post block runs
    /// after every iteration.
    function neverTaken(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                r := add(r, i)
                if eq(i, 1000) { break }
            }
        }
    }

    /// Two loops in one block: the first breaks, the second runs to completion, so the break
    /// must not carry over to the statement after it.
    function twoLoops(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                r := add(r, 1)
                if eq(i, 1) { break }
            }
            for { let k := 0 } lt(k, 2) { k := add(k, 1) } {
                r := add(r, 10)
            }
        }
    }

    /// The zero slot is restored *before* the break, so every path out of the block leaves it
    /// clean and the block imports.
    function cleanBeforeBreak(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                mstore(0x60, i)
                mstore(0x60, 0)
                if eq(i, 1) { break }
                r := add(r, 1)
            }
        }
    }

    /// The condition reads storage the body writes before breaking: after the `break` the loop
    /// must leave without testing the condition again, exactly as Yul does. `and(lt(i, n),
    /// sload(0))` still bounds the loop by `i < n`.
    function condAfterBreak(uint256 n) external returns (uint256 r) {
        assembly {
            sstore(0, 1)
            for { let i := 0 } and(lt(i, n), iszero(iszero(sload(0)))) { i := add(i, 1) } {
                sstore(0, add(sload(0), 1))
                if eq(i, 1) { break }
                r := add(r, 1)
            }
        }
    }

    /// The condition reads a different slot on every test, so the number of tests is what a
    /// lowering can get wrong: `n = 0` still tests `sload(10)` once, a complete run tests
    /// `sload(10)`, `sload(11)`, `sload(12)`, and a `break` stops the tests. The `i == 99` break
    /// is never taken here, so this is the break-capable loop's normal-exit path.
    function readsPerTest(uint256 n) external returns (uint256 r) {
        assembly {
            sstore(10, 1)
            sstore(11, 1)
            sstore(12, 1)
            for { let i := 0 } and(lt(i, n), sload(add(10, i))) { i := add(i, 1) } {
                r := add(r, 1)
                if eq(i, 99) { break }
            }
        }
    }

    /// The same loop with a `break` on its first iteration: the condition is tested once, before
    /// that body, and not again after the jump.
    function readsStopAtBreak(uint256 n) external returns (uint256 r) {
        assembly {
            sstore(10, 1)
            for { let i := 0 } and(lt(i, n), sload(add(10, i))) { i := add(i, 1) } {
                r := add(r, 1)
                if eq(i, 0) { break }
            }
        }
    }

    /// Unused, and reachable from no function above.
    function unused(uint256 x) external pure returns (uint256) {
        return x + 1;
    }
}
