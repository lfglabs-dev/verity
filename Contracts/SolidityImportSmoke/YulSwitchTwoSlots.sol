// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// An inline-assembly `switch` evaluates its selector once and runs exactly one arm: the first
// `case` whose word literal equals the selector, else `default` when that arm exists. The
// importer lowers it to one exclusive chain of comparisons over a single bound selector word, so
// these functions pin the parts a naive lowering gets wrong: a dropped `default` (initial 99 is
// distinct from `default` 9), an arm that reassigns the selector's source variable, arm-local
// `let` declarations, assignment to an enclosing Yul local, a nested switch and a computed
// selector. `rawStorage` writes and reads raw storage inside an arm, which must keep the model's
// whole-root raw-storage field alive. The contract has two state variables so the pair with
// `YulSwitchOneSlot` checks that the body the importer produces does not depend on the contract's
// state-variable count.
contract YulSwitchTwoSlots {
    uint256 internal stored;
    uint256 internal unrelated;

    function unused() external { unrelated = 1; }

    function pick(uint256 x) external pure returns (uint256 r) {
        uint256 result = 99;
        assembly {
            switch x
            case 0 { result := 7 }
            case 1 { result := 11 }
            default { result := 9 }
        }
        return result;
    }

    function noDefault(uint256 x) external pure returns (uint256 r) {
        uint256 result = 99;
        assembly {
            switch x
            case 0 { result := 7 }
            case 1 { result := 11 }
        }
        return result;
    }

    function nested(uint256 x, uint256 y) external pure returns (uint256 r) {
        uint256 result = 99;
        assembly {
            switch x
            case 0 {
                switch y
                case 0 { result := 1 }
                case 1 { result := 2 }
                default { result := 3 }
            }
            default { result := 4 }
        }
        return result;
    }

    function computed(uint256 x) external pure returns (uint256 r) {
        uint256 result = 99;
        assembly {
            switch mod(x, 2)
            case 0 { result := 100 }
            case 1 { result := 101 }
            default { result := 102 }
        }
        return result;
    }

    function selectorReassigned(uint256 x) external pure returns (uint256 r) {
        uint256 result = 99;
        assembly {
            let s := x
            switch s
            case 0 { s := 5 }
            case 5 { result := 1 }
            default { result := 2 }
        }
        return result;
    }

    function outerLocal(uint256 x) external pure returns (uint256 r) {
        assembly {
            let acc := 1
            switch x
            case 0 { acc := 3 }
            case 1 { acc := add(acc, 4) }
            default { acc := mul(acc, 6) }
            r := acc
        }
    }

    function armLocal(uint256 x) external pure returns (uint256 r) {
        assembly {
            switch x
            case 0 {
                let t := 12
                r := t
            }
            case 1 {
                let t := 13
                r := t
            }
            default {
                let t := 14
                r := add(t, 1)
            }
        }
    }

    function maxWord(uint256 x) external pure returns (uint256 r) {
        uint256 result = 0;
        assembly {
            switch x
            case 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff { result := 21 }
            case 0 { result := 22 }
            default { result := 23 }
        }
        return result;
    }

    function revertArm(uint256 x) external pure returns (uint256 r) {
        uint256 result = 42;
        assembly {
            switch x
            case 0 {
                mstore(0, 0xdeadbeef)
                revert(0x1c, 4)
            }
            default { result := 43 }
        }
        return result;
    }

    function rawStorage(uint256 x, uint256 v) external returns (uint256 r) {
        assembly {
            switch x
            case 0 {
                sstore(0, v)
                r := sload(0)
            }
            default {
                sstore(0, add(v, 1))
                r := sload(0)
            }
        }
    }
}
