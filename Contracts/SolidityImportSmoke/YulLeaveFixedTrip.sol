// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Yul `leave` in a nested block, with the argument selecting the leaving branch: the result is
// piecewise in `x`, so the imported model is a Lean theorem over the actual import for every word —
// `10` when the block leaves (`x = 0`), `111` otherwise (`YulLeaveChecks`). A lowering that turned
// `leave` into a `break`, a no-op, or a return that dropped the value assigned before it changes one
// of the two cases.
contract YulLeaveFixedTrip {
    /// The argument is the leaving index: `x = 0` leaves the function from inside a nested block
    /// after `out := 7`, while every other `x` falls through for `7 + 1 + 100`. The caller's `+ 3`
    /// runs on both paths, so `leave` exits the function and not the whole assembly block.
    function leaveInNestedBlock(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                out := 7
                {
                    if eq(v, 0) { leave }
                    out := add(out, 1)
                }
                out := add(out, 100)
            }
            r := add(f(x), 3)
        }
    }
}
