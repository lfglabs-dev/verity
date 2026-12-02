// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Yul `continue` in a state-changing entry point. `change` runs three loops whose results all reach
// storage: a loop whose `continue` skips a tail body statement while the post block still moves the
// accumulator, a nested loop whose inner `continue` leaves the outer loop's progress alone, and a
// loop that mixes `continue` and `break`, so a lowering that turns `continue` into a no-op, into a
// `break`, or into a skip of the post block changes `total`.
contract SequenceFixture {
    uint256 private total;
    uint256 private last;

    function change(uint256 x) external returns (uint256) {
        uint256 n = x % 4;
        uint256 r;
        assembly ("memory-safe") {
            for { let i := 0 } lt(i, n) { i := add(i, 1) r := add(r, 10) } {
                if eq(i, 1) { continue }
                r := add(r, 100)
            }
        }
        uint256 s;
        assembly ("memory-safe") {
            for { let i := 0 } lt(i, 2) { i := add(i, 1) } {
                for { let j := 0 } lt(j, n) { j := add(j, 1) } {
                    if eq(j, 0) { continue }
                    s := add(s, 1)
                }
                s := add(s, 10)
            }
        }
        uint256 t;
        assembly ("memory-safe") {
            for { let i := 0 } lt(i, n) { i := add(i, 1) t := add(t, 3) } {
                if eq(i, 1) { continue }
                if eq(i, 2) { break }
                t := add(t, 7)
            }
        }
        last = n;
        total = total + r + s + t;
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
