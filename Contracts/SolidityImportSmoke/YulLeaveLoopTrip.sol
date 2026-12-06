// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Yul `leave` from a `for` loop with a fixed, small trip count and the argument as the leaving
// index: the trip count does not depend on the input, so the piecewise return is a Lean theorem
// over the actual import for every word — `0` when the first iteration leaves, `11` when the second
// does, and `122` for every index at or above the trip count (`YulLeaveChecks`). The loop's `post`
// block (`+10`) and the post-loop statement (`+100`) are observable in the `122`, so a lowering that
// ran them after a `leave` — or that treated `leave` as a `break`, which would still add `100` —
// changes one of the three cases.
contract YulLeaveLoopTrip {
    /// The argument is the leaving index of a two-iteration loop: `x = 0` leaves from the first
    /// iteration with `out = 0`, `x = 1` leaves from the second with `out = 11`, and every other
    /// `x` falls through both iterations for `1 + 10 + 1 + 10 + 100`.
    function leaveFromLoop(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                for { let i := 0 } lt(i, 2) { i := add(i, 1) out := add(out, 10) } {
                    if eq(i, v) { leave }
                    out := add(out, 1)
                }
                out := add(out, 100)
            }
            r := f(x)
        }
    }
}
