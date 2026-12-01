// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Bounded Yul `for` loops in a state-changing entry point. `change` runs three loops whose
// results all reach storage: a counted loop whose body reads the counter before the post block
// moves it (so a body/post swap changes the sum), a loop whose initialization runs on the
// zero-iteration pass, and a shrinking loop that reaches zero in `bit length` iterations.
contract SequenceFixture {
    uint256 private total;
    uint256 private last;

    function change(uint256 x) external returns (uint256) {
        uint256 n = x % 5;
        uint256 r;
        assembly ("memory-safe") {
            for { let i := 0 } lt(i, n) { i := add(i, 1) } { r := add(r, i) }
        }
        uint256 s;
        assembly ("memory-safe") {
            for { s := 100 } lt(n, 3) { } {
                n := add(n, 1)
                s := add(s, 1)
            }
        }
        uint256 t = x;
        uint256 c;
        assembly ("memory-safe") {
            for { } t { } {
                t := shr(1, t)
                c := add(c, 1)
            }
        }
        last = s;
        total = total + r + s + c;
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
