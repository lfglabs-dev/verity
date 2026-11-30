// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// Word-valued Yul `switch` in a state-changing entry point: a switch with a `default` arm, a
// switch without `default` (its destination must stay untouched), and a switch on a computed
// selector. The importer binds the selector once and runs exactly one arm, so a dropped `default`
// changes `total` and the A/B/C campaign detects it.
contract SequenceFixture {
    uint256 private total;
    uint256 private last;

    function change(uint256 x) external returns (uint256) {
        uint256 v = x % 8;
        uint256 r;
        assembly ("memory-safe") {
            switch v
            case 0 { r := 100 }
            case 1 { r := 101 }
            case 2 { r := 102 }
            default { r := 999 }
        }
        uint256 s;
        assembly ("memory-safe") {
            switch v
            case 0 { s := 7 }
            case 1 { s := 11 }
        }
        uint256 t;
        assembly ("memory-safe") {
            switch mod(x, 3)
            case 0 { t := 5 }
            case 1 { t := 6 }
        }
        last = s;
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
