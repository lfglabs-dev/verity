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

// solc also accepts the boolean literals as case values (`kind: "bool"`); they are not words, and
// the importer refuses them rather than reading `true` as 1.
contract BoolCaseC {
    function run(uint256 x) external pure returns (uint256 r) {
        assembly {
            switch x
            case true { r := 1 }
            default { r := 2 }
        }
    }
}

// An unbounded loop in an arm has no proven progress step; it fails inside the arm whether or not
// the selector selects it.
contract LoopArmC {
    function run(uint256 x) external pure returns (uint256 r) {
        assembly {
            switch x
            case 0 { r := 1 }
            case 1 {
                for { let i := 0 } lt(i, 2) {} { r := add(r, i) }
            }
            default { r := 2 }
        }
    }
}

// The arms write the scratch word, but not on every path, so the revert data is not established
// after the switch. The importer must reject the range instead of treating an arm's write as
// unconditional.
contract ConditionalRevertDataC {
    function run(uint256 x) external pure returns (uint256 r) {
        assembly {
            switch x
            case 0 { mstore(0, 0xdeadbeef) }
            default { mstore(0, 0xcafebabe) }
            revert(0x1c, 4)
        }
    }
}

// A code read of the executing contract's own address is a whole-root restriction; it must still
// be enforced when the read sits inside a switch arm.
contract CodeReadArmC {
    function run(uint256 x) external view returns (uint256 r) {
        assembly {
            switch x
            case 0 { r := extcodesize(address()) }
            default { r := 1 }
        }
    }
}

// A Yul function definition in an arm is a statement the importer does not lower at all; it fails
// inside the arm whether or not the selector selects it.
contract FunctionDefArmC {
    function run(uint256 x) external pure returns (uint256 r) {
        assembly {
            switch x
            case 0 { r := 1 }
            case 1 {
                function h() {}
            }
            default { r := 2 }
        }
    }
}
