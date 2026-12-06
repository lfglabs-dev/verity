// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Yul `leave` in a state-changing entry point. `change` runs a nested block whose `leave` keeps the
// value assigned before it, a loop whose `leave` skips the rest of the body, the post block and the
// post-loop statement, an inner loop whose `leave` exits the outer loop too, and a `0`-return helper
// that `leave`s between two `sstore`s. Every outcome reaches storage, so a lowering that turned
// `leave` into a `break`, into a no-op, or into a return that dropped the value assigned before it
// changes `total`.
contract SequenceFixture {
    uint256 private total;
    uint256 private last;

    function change(uint256 x) external returns (uint256) {
        uint256 n = x % 4;
        uint256 a;
        assembly ("memory-safe") {
            function block(v) -> out {
                out := 5
                { if eq(v, 0) { leave } out := add(out, 1) }
                out := add(out, 10)
            }
            a := add(block(n), 100)
        }
        uint256 b;
        assembly ("memory-safe") {
            function loop(v) -> out {
                for { let i := 0 } lt(i, 3) { i := add(i, 1) out := add(out, 10) } {
                    if eq(i, v) { leave }
                    out := add(out, 1)
                }
                out := add(out, 1000)
            }
            b := loop(n)
        }
        uint256 c;
        assembly ("memory-safe") {
            function nested(v) -> out {
                for { let i := 0 } lt(i, 2) { i := add(i, 1) out := add(out, 100) } {
                    for { let j := 0 } lt(j, 2) { j := add(j, 1) out := add(out, 1) } {
                        if eq(add(i, j), v) { leave }
                    }
                    out := add(out, 5)
                }
            }
            c := nested(n)
        }
        uint256 d;
        assembly ("memory-safe") {
            function pre(v) -> out {
                let j := 0
                for { if eq(v, 0) { leave } if eq(v, 1) { leave } let i := 0 } lt(i, 2) {
                    i := add(i, 1)
                    j := add(j, 1)
                    out := add(out, 10)
                } {
                    out := add(out, 1)
                }
                out := add(out, add(1000, j))
            }
            d := pre(n)
        }
        uint256 postSum;
        assembly ("memory-safe") {
            function fromPost(exitAt) -> out {
                for { let j := 0 } lt(j, 2) {
                    j := add(j, 1)
                    if eq(j, exitAt) { leave }
                    out := add(out, 10)
                } {
                    out := add(out, 1)
                }
                out := add(out, 100)
            }
            // `leave` skips the callee's post tail, not the next caller iteration.
            for { let i := 0 } lt(i, 2) { i := add(i, 1) } {
                let term := fromPost(add(n, i))
                postSum := add(postSum, term)
            }
        }
        assembly ("memory-safe") {
            function bump(v) {
                sstore(0, add(sload(0), 1))
                if eq(v, 0) { leave }
                sstore(0, add(sload(0), 1000))
            }
            bump(n)
        }
        last = n;
        total = total + a + b + c + d + postSum;
        return total;
    }

    function fail() external pure {
        assembly ("memory-safe") {
            mstore(0, 0xdeadbeef)
            revert(0x1c, 4)
        }
    }

    function read() external view returns (uint256) {
        return total + last;
    }
}
