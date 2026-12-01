// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// Word-valued Yul `for` loops in a state-changing entry point (`check_storage_mutations.py`):
// exercises full-256-bit dividing loops (`for {} cur { cur := div(cur, 2) }` taking 256 steps on
// `2^255` and `type(uint256).max`), `powFixed` exponentiation by squaring with `revert(0, 0)` on
// overflow, monotone ascending `lt(i, k)` with `pre`/`body`/`post` lexical scoping, and nested
// `YulSwitch` + `YulForLoop`. Dropping `pre`, `post`, or capping the dividing bound below 256
// changes `total`/`last` and is killed by the differential mutant harness.
contract SequenceFixture {
    uint256 private constant SCALE = 1e18;
    uint256 private total;
    uint256 private last;

    function change(uint256 x) external returns (uint256) {
        uint256 mode = x % 4;
        uint256 acc;
        if (mode == 0) {
            uint256 cur = x;
            assembly ("memory-safe") {
                for {} cur { cur := div(cur, 2) } {
                    acc := add(acc, 1)
                }
            }
        } else if (mode == 1) {
            uint256 base = 1e18 + (x % 5) * 2e17;
            uint256 n = (x >> 4) % 9;
            acc = (n % 2 == 0) ? SCALE : base;
            assembly ("memory-safe") {
                let half := div(SCALE, 2)
                for { n := div(n, 2) } n { n := div(n, 2) } {
                    let xx := mul(base, base)
                    if iszero(eq(div(xx, base), base)) { revert(0, 0) }
                    let xxRound := add(xx, half)
                    if lt(xxRound, xx) { revert(0, 0) }
                    base := div(xxRound, SCALE)
                    if mod(n, 2) {
                        let zx := mul(acc, base)
                        if and(iszero(iszero(base)), iszero(eq(div(zx, base), acc))) { revert(0, 0) }
                        let zxRound := add(zx, half)
                        if lt(zxRound, zx) { revert(0, 0) }
                        acc := div(zxRound, SCALE)
                    }
                }
            }
        } else if (mode == 2) {
            uint256 lim = (x >> 2) % 7;
            assembly ("memory-safe") {
                let outerVal := 3
                for {
                    let i := 0
                    let stepTag := 5
                    outerVal := add(outerVal, 2)
                } lt(i, lim) {
                    let y := 4
                    i := add(i, 1)
                    outerVal := add(outerVal, add(stepTag, y))
                } {
                    let freshZero
                    freshZero := add(freshZero, 1)
                    let y := 10
                    outerVal := add(outerVal, add(freshZero, add(y, i)))
                }
                let i := 100
                acc := add(outerVal, i)
            }
        } else {
            assembly ("memory-safe") {
                switch and(shr(2, x), 1)
                case 0 {
                    for { let cur := x } gt(cur, 0) { cur := shr(8, cur) } {
                        acc := add(acc, add(and(cur, 0xff), 1))
                    }
                }
                default {
                    if eq(and(shr(3, x), 3), 3) { revert(0, 0) }
                    for { let off := 0 } lt(off, 64) { off := add(off, 32) } {
                        acc := add(acc, add(off, 7))
                    }
                }
            }
        }
        last = acc;
        total = uncheckedAdd(total, acc);
        return total;
    }

    function uncheckedAdd(uint256 a, uint256 b) internal pure returns (uint256) {
        unchecked { return a + b; }
    }

    function fail() external pure {
        assembly ("memory-safe") {
            revert(0, 0)
        }
    }

    function read() external view returns (uint256) {
        unchecked { return total + last; }
    }
}
