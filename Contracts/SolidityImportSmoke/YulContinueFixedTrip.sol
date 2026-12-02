// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Yul `continue` with a fixed, small trip count and the argument as the skip index: the trip count
// does not depend on the input, so the imported model can be evaluated for every word and the
// piecewise return is a Lean theorem over the actual import (`YulContinueChecks`). A lowering that
// skipped the post block, or that left the loop like a `break`, changes one of the cases.
contract YulContinueFixedTrip {
    /// The argument is the skip index of a two-iteration loop: the post block adds `10` on both
    /// iterations and the body adds `1 + i`, so skipping the first iteration returns `22`, the
    /// second `21`, and an out-of-range index falls through for `23`. The trip count is fixed,
    /// which is why the imported model can be evaluated for every `x` (`YulContinueChecks`).
    function fixedTripContinue(uint256 x) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 2) { i := add(i, 1) r := add(r, 10) } {
                if eq(i, x) { continue }
                r := add(r, 1)
                r := add(r, i)
            }
        }
    }
}
