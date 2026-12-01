// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Stateful multi-function fixture for the 4-cell (`solc 0.8.34` & `0.8.38` x `via-IR` & `legacy`)
// A/B/C differential campaign (`check_yul_for_loop.py`, #3049).
contract YulForLoopCampaignFixture {
    uint256 internal constant SCALE = 1e18;

    uint256 private accum;
    uint256 private lastOut;
    uint256 private calls;

    function powFixed(uint256 x, uint256 n) public pure returns (uint256 z) {
        if (x == 0) {
            return n == 0 ? SCALE : 0;
        }
        z = (n % 2 == 0) ? SCALE : x;
        assembly ("memory-safe") {
            let half := div(SCALE, 2)
            for { n := div(n, 2) } n { n := div(n, 2) } {
                let xx := mul(x, x)
                if iszero(eq(div(xx, x), x)) { revert(0, 0) }
                let xxRound := add(xx, half)
                if lt(xxRound, xx) { revert(0, 0) }
                x := div(xxRound, SCALE)
                if mod(n, 2) {
                    let zx := mul(z, x)
                    if and(iszero(iszero(x)), iszero(eq(div(zx, x), z))) { revert(0, 0) }
                    let zxRound := add(zx, half)
                    if lt(zxRound, zx) { revert(0, 0) }
                    z := div(zxRound, SCALE)
                }
            }
        }
    }

    function recordPow(uint256 x, uint256 n) external returns (uint256 z) {
        calls += 1;
        z = powFixed(x, n);
        lastOut = z;
        unchecked { accum += z; }
    }

    function recordHalving(uint256 n) external returns (uint256 steps) {
        calls += 1;
        assembly ("memory-safe") {
            for {} n { n := div(n, 2) } {
                steps := add(steps, 1)
            }
        }
        lastOut = steps;
        unchecked { accum += steps; }
    }

    function recordShrNibbles(uint256 val) external returns (uint256 out) {
        calls += 1;
        assembly ("memory-safe") {
            for { let cur := val } gt(cur, 0) { cur := shr(4, cur) } {
                out := add(mul(out, 17), and(cur, 0xf))
            }
        }
        lastOut = out;
        unchecked { accum += out; }
    }

    function recordAscend(uint256 start, uint256 count, uint256 failIdx) external returns (uint256 out) {
        calls += 1;
        uint256 bound;
        unchecked {
            uint256 span = count & 31;
            bound = start <= type(uint256).max - span ? start + span : type(uint256).max;
        }
        assembly ("memory-safe") {
            let outerAcc := 7
            for {
                let i := start
                let preBias := 3
                outerAcc := add(outerAcc, 2)
            } lt(i, bound) {
                let y := 5
                i := add(i, 1)
                outerAcc := add(outerAcc, add(preBias, y))
            } {
                if eq(i, failIdx) { revert(0, 0) }
                let freshZero
                freshZero := add(freshZero, 1)
                let y := 11
                outerAcc := add(outerAcc, add(freshZero, add(y, and(i, 0xff))))
            }
            let i := 100
            let y := 200
            out := add(outerAcc, add(i, y))
        }
        lastOut = out;
        unchecked { accum += out; }
    }

    function recordNestedSwitchFor(uint256 mode, uint256 x, uint256 k) external returns (uint256 out) {
        calls += 1;
        assembly ("memory-safe") {
            switch mod(mode, 3)
            case 0 {
                for { let i := 0 } lt(i, and(k, 7)) { i := add(i, 1) } {
                    switch mod(add(x, i), 3)
                    case 0 { out := add(out, 10) }
                    case 1 { out := add(out, 20) }
                    default { out := add(out, 30) }
                }
            }
            case 1 {
                for { let cur := x } iszero(iszero(cur)) { cur := div(cur, 4) } {
                    out := add(out, add(and(cur, 3), 1))
                }
            }
            default {
                for { let off := 0 } lt(off, and(k, 0x7f)) { off := add(off, 32) } {
                    out := add(out, add(off, and(x, 0xff)))
                }
            }
        }
        lastOut = out;
        unchecked { accum += out; }
    }

    function readState() external view returns (uint256, uint256, uint256) {
        return (accum, lastOut, calls);
    }
}
