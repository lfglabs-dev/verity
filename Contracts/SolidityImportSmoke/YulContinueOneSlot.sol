// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A Yul `continue` ends the current iteration of the innermost `for` loop: the rest of the body is
// skipped, the loop's `post` block still runs, and the condition is tested again. These functions
// pin the parts a naive lowering gets wrong: the post block running on a continuing iteration, the
// statements after the `continue` not running, a nested loop's `continue` leaving the outer loop
// alone, `continue` next to `break` in one loop, and a `continue` inside a `switch` arm or under
// nested `if`s skipping everything after it in the body. `stored` is the only state variable.
contract YulContinueOneSlot {
    uint256 internal stored;

    /// `continue` on an exact counter value: the iterations before and after it still add their
    /// counter, the continuing one adds nothing (`0 + 1 + 3 + 4`).
    function skipAt(uint256 n, uint256 skip) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                if eq(i, skip) { continue }
                r := add(r, i)
            }
        }
    }

    /// A storage update before the `continue` holds, the one after it is skipped, and later
    /// iterations run: `stored` counts `1` for the continuing iteration and `100` for the others.
    function skipAfterStore(uint256 n, uint256 skip) external returns (uint256) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                sstore(0, add(sload(0), 1))
                if eq(i, skip) { continue }
                sstore(0, add(sload(0), 100))
            }
        }
        return stored;
    }

    /// The post block runs after a `continue`: it adds `10` per iteration, while the tail body
    /// statement (`100`) is skipped on the continuing iteration.
    function postRunsAfterContinue(uint256 n, uint256 skip) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                if eq(i, skip) { continue }
                r := add(r, 100)
            }
        }
    }

    /// A `continue` on the first iteration: the tail statement is skipped there while the post
    /// block still runs, and the following iterations fall through as usual.
    function postOnFirstIteration(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                if eq(i, 0) { continue }
                r := add(r, 100)
            }
        }
    }

    /// A `continue` in the inner loop leaves only that loop: the inner tail is skipped on the
    /// continuing inner iteration, while the outer tail (`100`) runs on every outer iteration.
    function nestedInnerContinue(uint256 n, uint256 m, uint256 skip)
        external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                for { let j := 0 } lt(j, m) { j := add(j, 1) } {
                    if eq(j, skip) { continue }
                    r := add(r, 1)
                }
                r := add(r, 100)
            }
        }
    }

    /// An independent `continue` in both loops: the inner flag does not clobber the outer one, so
    /// an outer `continue` skips the inner loop and the outer tail but still runs the outer post.
    function nestedOuterAndInner(uint256 n, uint256 m, uint256 skipOuter, uint256 skipInner)
        external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                if eq(i, skipOuter) { continue }
                for { let j := 0 } lt(j, m) { j := add(j, 1) } {
                    if eq(j, skipInner) { continue }
                    r := add(r, 1)
                }
                r := add(r, 100)
            }
        }
    }

    /// `continue` before `break` in one loop: a `continue` skips a later `break` without leaving
    /// the loop, and still runs the post block.
    function continueAndBreak(uint256 n, uint256 skip, uint256 halt)
        external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                if eq(i, skip) { continue }
                if eq(i, halt) { break }
                r := add(r, 100)
            }
        }
    }

    /// `break` before `continue`: a taken `break` skips the later `continue` and the post block.
    function breakBeforeContinue(uint256 n, uint256 skip, uint256 halt)
        external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                if eq(i, halt) { break }
                if eq(i, skip) { continue }
                r := add(r, 100)
            }
        }
    }

    /// A `continue` inside one `switch` arm skips the statements after the `switch` too, while the
    /// other arm runs them.
    function inSwitch(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                switch mod(i, 2)
                case 0 { continue }
                default { r := add(r, 1) }
                r := add(r, 100)
            }
        }
    }

    /// A `continue` under two `if`s skips the rest of the body, including the statements after the
    /// outer `if`, and still runs the post block.
    function inNestedIf(uint256 n, uint256 limit, uint256 skip)
        external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                if lt(i, limit) {
                    if eq(i, skip) { continue }
                    r := add(r, 1)
                }
                r := add(r, 100)
            }
        }
    }

    /// A `let` written after `if ... { continue }` stays scoped to the continuation and its value
    /// is usable by the statements after it on every path that reaches them.
    function continueWithLetAfter(uint256 n, uint256 skip) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                if eq(i, skip) { continue }
                let v := mul(i, 2)
                r := add(r, v)
            }
        }
    }

    /// The counter step sits in the body *before* the `continue`, so it runs on every iteration and
    /// the loop still terminates: the positive control for the body-step-after-`continue` refusal.
    function bodyStepBeforeContinue(uint256 skip) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 5) { } {
                i := add(i, 1)
                if eq(i, skip) { continue }
                r := add(r, 1)
            }
        }
    }

    /// The zero slot is restored *before* the `continue`, so every path out of the block is clean:
    /// the positive control for the dirty-slot refusal in `YulContinueRejections.sol`.
    function cleanBeforeContinue(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                mstore(0x60, i)
                mstore(0x60, 0)
                if eq(i, 1) { continue }
                r := add(r, 1)
            }
        }
    }

    /// `continue` on the second of two fixed iterations: the post block adds `10` on both of them,
    /// the tail statement adds `100` on the one that falls through, so every input word gets the
    /// same `120`. The trip count does not depend on the argument, which is why the imported model
    /// can be evaluated for every `x` (see `fixedTripContinue_spec`).
    function fixedTripContinue(uint256 x) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 2) { i := add(i, 1) r := add(r, 10) } {
                if eq(i, 1) { continue }
                r := add(r, 100)
            }
        }
    }

    /// A `continue` in the inner loop leaves the outer loop alone: the outer loop runs both of its
    /// iterations and adds `100` after each, and the inner loop adds one per non-continuing
    /// iteration of its own two.
    function fixedTripNested(uint256 x) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 2) { i := add(i, 1) } {
                for { let j := 0 } lt(j, 2) { j := add(j, 1) } {
                    if eq(j, 1) { continue }
                    r := add(r, 1)
                }
                r := add(r, 100)
            }
        }
    }
}
