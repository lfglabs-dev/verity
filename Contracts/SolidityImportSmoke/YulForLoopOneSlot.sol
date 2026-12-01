// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Word-valued Yul `for` loops (`YulForLoop`) in inline assembly (#3049).
// Covers:
// - `powFixed`: iterative fixed-point exponentiation by squaring (`n := div(n, 2)`, nested `if`,
//   `revert(0, 0)` on mul/add overflow, full 256-bit exponents up to `type(uint256).max`);
// - `fullBitHalving`: empty `pre` (`for {} n { n := div(n, 2) }`), exercising all 256 steps on
//   `2^255` and `type(uint256).max`;
// - `shrPopSteps`: right-shift progress (`cur := shr(4, cur)`) with `gt(cur, 0)` and `pre` `let`;
// - `ascendSum`: monotone ascending `lt(i, bound)` with `i := add(i, 1)` (including `start >= bound`
//   and high-word bounds up to `type(uint256).max`);
// - `ascendStride`: multi-word stride `off := add(off, 32)` under proven-bounded `and(x, 0xff)`;
// - `lexicalScopes`: `pre` `let` visible in `cond`/`body`/`post` and unavailable after the loop,
//   uninitialized `body` `let` reset to zero each iteration, `body` `let y` isolated from `post`
//   `let y`, and re-declarations of `i`, `preFactor`, and `y` after the loop;
// - `nestedSwitchAndFor`: `YulForLoop` inside `YulSwitch`, `YulSwitch` inside `YulForLoop`, and
//   nested `YulForLoop` inside `YulForLoop`;
// - `revertShortCircuit`: `revert(0, 0)` aborting remaining iterations and post-assembly statements;
// - `narrowLocalUpdate`: narrow (`uint8`, `bool`) Solidity local updates across iterations;
// - `rawStorageLoop`: raw storage writes and reads inside `YulForLoop` preserving `usedRawStorage`.
// Paired with `YulForLoopTwoSlots` to check state-variable-count invariance.
contract YulForLoopOneSlot {
    uint256 internal constant SCALE = 1e18;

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
