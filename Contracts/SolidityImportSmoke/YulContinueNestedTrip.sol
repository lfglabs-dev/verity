// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Yul `continue` in an inner loop with a fixed trip count and the argument as the skip index: the
// outer loop must still run its iterations, and the skip must leave the other inner iteration
// observable, so a lowering that left the inner loop (a `break`) changes the answer. The
// single-outer-iteration form carries the theorems over every word (`102`, `101` and `103`).
contract YulContinueNestedTrip {
    /// The same skip index in an inner loop: the inner body adds `1 + j`, so skipping the first
    /// inner iteration returns `204`, the second `202`, and an out-of-range index falls through for
    /// `206`; the outer loop's `100` runs on both of its iterations in every case. The skip leaves
    /// the other inner iteration observable, so a `break` there would return `200` instead.
    function fixedTripNested(uint256 x) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 2) { i := add(i, 1) } {
                for { let j := 0 } lt(j, 2) { j := add(j, 1) } {
                    if eq(j, x) { continue }
                    r := add(r, 1)
                    r := add(r, j)
                }
                r := add(r, 100)
            }
        }
    }

    /// The same inner-loop skip in a *single* outer iteration, so the imported model unrolls to two
    /// inner iterations only and the innermost-loop scope is a Lean theorem rather than a value
    /// check: skipping the first inner iteration leaves the second observable (`102`), skipping the
    /// second gives `101`, and an out-of-range index falls through for `103`.
    function fixedTripNestedOnce(uint256 x) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 1) { i := add(i, 1) } {
                for { let j := 0 } lt(j, 2) { j := add(j, 1) } {
                    if eq(j, x) { continue }
                    r := add(r, 1)
                    r := add(r, j)
                }
                r := add(r, 100)
            }
        }
    }
}
