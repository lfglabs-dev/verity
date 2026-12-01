// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A Yul `for` loop runs its initialization once, then tests the condition, runs the body and
// finally the post block, retesting the condition after each post. The importer lowers it onto a
// bounded loop with the same guard, so these functions pin the parts a naive lowering gets wrong:
// the initialization running exactly once even when the body never runs, the body running before
// the post block, both counter directions, and the shrinking steps (`shr`, `shl`, `div`,
// `and(v, sub(v, 1))`) that reach zero within 256 iterations. `stored` is the only state
// variable: the pair with `YulForLoopOneSlot` checks that the body the importer produces does not
// depend on the contract's state-variable count.
contract YulForLoopTwoSlots {
    uint256 internal stored;

    /// One more state variable than `YulForLoopOneSlot`: the imported bodies must be identical.
    uint256 internal other;

    /// `lt(i, n)` with `i := add(i, 1)`: the body reads `i` before the post block moves it, so a
    /// swap of body and post would return the wrong total.
    function counted(uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } { r := add(r, i) }
        }
        return r;
    }

    /// A non-zero start: the initialization seeds the counter and the bound is dynamic.
    function fromStart(uint256 s, uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { let i := s } lt(i, n) { i := add(i, 1) } { r := add(r, i) }
        }
        return r;
    }

    /// The step lives in the body, not the post block, and its stride comes from a literal bound.
    function strided(uint256 i) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } lt(i, 8) { } {
                r := add(r, i)
                i := add(i, 3)
            }
        }
        return r;
    }

    /// A decreasing counter with a truthy condition: the loop stops once `i` reaches zero.
    function downward(uint256 i) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } i { } {
                r := add(r, i)
                i := sub(i, 1)
            }
        }
        return r;
    }

    /// A decreasing counter with a strided step and a literal floor.
    function downTo(uint256 i) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } gt(i, 3) { } {
                r := add(r, i)
                i := sub(i, 2)
            }
        }
        return r;
    }

    /// `shr(1, n)` per iteration: the count is the bit length of `n`.
    function shrink(uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } n { } {
                n := shr(1, n)
                r := add(r, 1)
            }
        }
        return r;
    }

    /// The initialization already halves the counter once, so the count is one less than the bit
    /// length (and zero for a zero input).
    function shrinkPre(uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { n := shr(1, n) } n { n := shr(1, n) } { r := add(r, 1) }
        }
        return r;
    }

    /// `shr(2, x)` drops two bits per iteration.
    function shiftTwo(uint256 x) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } x { } {
                x := shr(2, x)
                r := add(r, 1)
            }
        }
        return r;
    }

    /// `div(x, 10)` per iteration.
    function divTen(uint256 x) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } x { } {
                x := div(x, 10)
                r := add(r, 1)
            }
        }
        return r;
    }

    /// `and(x, sub(x, 1))` clears the lowest set bit, so the count is the popcount.
    function clearBits(uint256 x) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } x { } {
                x := and(x, sub(x, 1))
                r := add(r, 1)
            }
        }
        return r;
    }

    /// `shl(1, x)` moves the counter upward until it is zero, which the count must bound too.
    function grow(uint256 x) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } iszero(lt(x, 8)) { } {
                r := add(r, 1)
                x := shl(1, x)
            }
        }
        return r;
    }

    /// A conjunction condition: the loop also stops once the accumulator reaches its cap, so the
    /// count must come from the counter's own conjunct.
    function capped(uint256 i, uint256 acc, uint256 limit) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } and(lt(i, 64), lt(acc, limit)) { i := add(i, 1) } {
                r := add(r, i)
                acc := add(acc, 1)
            }
        }
        return r;
    }

    /// The initialization runs once even when the condition is already false: the body must not
    /// run and `r` must keep the seeded value.
    function zeroIterations(uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { r := 100 } lt(n, 5) { } {
                n := add(n, 1)
                r := add(r, 1)
            }
        }
        return r;
    }

    /// A literal-false condition: the initialization runs once and the loop stops immediately.
    function constFalse(uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { r := 7 } 0 { } { n := add(n, 1) }
        }
        return r;
    }

    /// The `let` declared in the initialization stays visible in the condition, body and post
    /// block, and does not escape the loop.
    function outerLocal(uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { let t := 0 } lt(t, 3) { t := add(t, 1) } { r := add(r, t) }
        }
        return r;
    }

    /// A triangular nest: the inner loop's bound is the outer loop's counter.
    function nested(uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                for { let j := 0 } lt(j, i) { j := add(j, 1) } { r := add(r, 1) }
            }
        }
        return r;
    }

    /// A loop inside a `switch` arm, and an `if` inside a loop body.
    function inSwitch(uint256 x) external pure returns (uint256) {
        uint256 r;
        assembly {
            switch x
            case 0 {
                for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                    if iszero(i) { r := add(r, 10) }
                    r := add(r, 1)
                }
            }
            default { r := 99 }
        }
        return r;
    }

    /// A revert inside the body skips the rest of that iteration and the loop, and a loop that
    /// runs zero times never reaches it.
    function revertInLoop(uint256 n) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } lt(r, 2) { } {
                r := add(r, 1)
                if eq(r, 2) { revert(0, 0) }
            }
        }
        return r;
    }

    /// Raw storage written and read inside the body: the loop must keep the model's whole-root
    /// raw-storage fact alive.
    function storageLoop(uint256 n) external returns (uint256) {
        uint256 r;
        assembly {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                sstore(i, add(sload(i), 1))
                r := add(r, sload(i))
            }
        }
        return r;
    }

    /// The largest word needs the full 256 halvings, the boundary of the shrinking bound.
    function maxWord(uint256 x) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } x { } {
                x := shr(1, x)
                r := add(r, 1)
            }
        }
        return r;
    }

    /// `iszero(eq(i, 0))` is the `i ≠ 0` test: an equality with zero is a zero test only once
    /// negated, so this loop runs while `i` is nonzero and the count is exactly `i`.
    function notZero(uint256 i) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } iszero(eq(i, 0)) { } {
                r := add(r, i)
                i := sub(i, 1)
            }
        }
        return r;
    }

    /// An inclusive decreasing bound: `iszero(lt(i, 3))` holds while `i >= 3`, so the negation
    /// of a single comparison still proves a floor the counter steps down to.
    function downInclusive(uint256 i) external pure returns (uint256) {
        uint256 r;
        assembly {
            for { } iszero(lt(i, 3)) { } {
                r := add(r, i)
                i := sub(i, 1)
            }
        }
        return r;
    }

    /// Unused, and reachable from no function above: the imported bodies must not depend on it.
    function unused(uint256 x) external pure returns (uint256) {
        return x + 1;
    }
}
