// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Rejections for the word-valued Yul `switch` subset. Each contract holds one shape the importer
// does not lower, so the diagnostic below stays located at the construct that caused it. The
// importer rejects statically: an unsupported arm fails even when the example input would not
// select it, because importing only the reachable arm would claim a model of the whole switch.

// A `case` label must be an untyped word literal or `default`. solc accepts a string literal
// there; the importer refuses to read it as a number.
contract StringCaseC {
    function run(uint256 x) external pure returns (uint256 r) {
        assembly {
            switch x
            case "abc" { r := 1 }
            default { r := 2 }
        }
    }
}

// A loop in an arm is a statement the importer does not lower at all; it fails inside the arm
// whether or not the selector selects it.
contract LoopArmC {
    function run(uint256 x) external pure returns (uint256 r) {
        assembly {
            switch x
            case 0 { r := 1 }
            case 1 {
                for { let i := 0 } lt(i, 2) { i := add(i, 1) } { r := add(r, i) }
            }
            default { r := 2 }
        }
    }
}
