// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Paired with `YulForLoopOneSlot` (#3049): adds one unrelated state variable and one unused
// external function so `YulForLoopChecks` verifies state-variable-count invariance on both
// `legacy` and `via-IR` pipelines.
contract YulForLoopTwoSlots {
    uint256 internal constant SCALE = 1e18;
    uint256 internal unrelated;

    function unused() external { unrelated = 1; }

    function powFixed(uint256 x, uint256 n) external pure returns (uint256 z) {
        if (x == 0) {
            return n == 0 ? SCALE : 0;
        }
        z = (n % 2 == 0) ? SCALE : x;
        assembly {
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

    function fullBitHalving(uint256 n) external pure returns (uint256 steps) {
        assembly {
            for {} n { n := div(n, 2) } {
                steps := add(steps, 1)
            }
        }
    }

    function shrPopSteps(uint256 n) external pure returns (uint256 acc) {
        assembly {
            for { let cur := n } gt(cur, 0) { cur := shr(4, cur) } {
                acc := add(mul(acc, 17), and(cur, 0xf))
            }
        }
    }

    function ascendSum(uint256 start, uint256 bound) external pure returns (uint256 acc) {
        assembly {
            for { let i := start } lt(i, bound) { i := add(i, 1) } {
                acc := add(acc, add(mul(i, 3), 1))
            }
        }
    }

    function ascendStride(uint256 x) external pure returns (uint256 acc) {
        assembly {
            for { let off := 0 } lt(off, and(x, 0xff)) { off := add(off, 32) } {
                acc := add(acc, add(off, 1))
            }
        }
    }

    function lexicalScopes(uint256 x) external pure returns (uint256 r) {
        assembly {
            let outerAcc := x
            for {
                let i := 0
                let preFactor := 7
                outerAcc := add(outerAcc, 5)
            } lt(i, 3) {
                let y := 4
                i := add(i, 1)
                outerAcc := add(outerAcc, add(preFactor, y))
            } {
                let freshZero
                freshZero := add(freshZero, 2)
                let y := 10
                outerAcc := add(outerAcc, add(freshZero, add(y, i)))
            }
            let i := 100
            let preFactor := 200
            let y := 300
            r := add(outerAcc, add(i, add(preFactor, y)))
        }
    }

    function nestedSwitchAndFor(uint256 mode, uint256 x, uint256 k) external pure returns (uint256 r) {
        assembly {
            switch mode
            case 0 {
                for { let i := 0 } lt(i, and(k, 7)) { i := add(i, 1) } {
                    switch mod(add(x, i), 3)
                    case 0 { r := add(r, 10) }
                    case 1 { r := add(r, 20) }
                    default { r := add(r, 30) }
                }
            }
            case 1 {
                for { let cur := x } iszero(iszero(cur)) { cur := div(cur, 4) } {
                    r := add(r, add(and(cur, 3), 1))
                }
            }
            default {
                for { let i := 0 } lt(i, and(x, 3)) { i := add(i, 1) } {
                    for { let j := 0 } lt(j, and(k, 3)) { j := add(j, 1) } {
                        r := add(r, add(mul(i, 5), add(j, 1)))
                    }
                }
            }
        }
    }

    function revertShortCircuit(uint256 limit, uint256 badAt) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, and(limit, 15)) { i := add(i, 1) } {
                if eq(i, badAt) { revert(0, 0) }
                r := add(r, add(i, 1))
            }
        }
        r = r + 1000;
    }

    function narrowLocalUpdate(uint256 k) external pure returns (uint8 narrowOut, bool flagOut) {
        uint8 localByte = 1;
        bool localFlag = false;
        assembly {
            for { let i := 0 } lt(i, and(k, 7)) { i := add(i, 1) } {
                localByte := add(localByte, 0x103)
                localFlag := mod(localByte, 2)
            }
        }
        return (localByte, localFlag);
    }

    function rawStorageLoop(uint256 count, uint256 seed) external returns (uint256 r) {
        assembly {
            let lim := and(count, 3)
            for { let i := 0 } lt(i, lim) { i := add(i, 1) } {
                sstore(i, add(seed, mul(i, 11)))
                r := add(r, sload(i))
            }
        }
    }
}
