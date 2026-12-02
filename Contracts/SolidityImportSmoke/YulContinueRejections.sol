// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A loop that may `continue` carries the loop's exit flag, so the statements after the jump are
// fenced off in their own scope. A block that writes the zero slot or the free-memory pointer
// before a `continue` and restores it only after therefore does not restore it at all on the
// continuing path, and the importer refuses that block rather than record a restoration the EVM
// may not perform. A `continue` also does not make an unbounded loop boundable: a counter step
// written after the jump never runs on a continuing iteration.

contract ContinueSkipsBodyStepC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly { for { let i := 0 } lt(i, 4) { } { if eq(i, 2) { continue } i := add(i, 1) r := add(r, i) } }
        return r;
    }
}

contract ZeroSlotContinueC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly { for { let i := 0 } lt(i, 4) { i := add(i, 1) } { mstore(0x60, i) if eq(i, 2) { continue } mstore(0x60, 0) } }
        return r;
    }
}

contract FreePointerContinueC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly { let p := mload(0x40) for { let i := 0 } lt(i, 4) { i := add(i, 1) } { mstore(0x40, 0x80) if eq(i, 2) { continue } mstore(0x40, p) } }
        return r;
    }
}

contract UnboundedContinueLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly { for { let i := 0 } 1 { i := add(i, 1) } { if eq(i, x) { continue } r := add(r, 1) } }
        return r;
    }
}

contract ScratchWriteBeforeContinueC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly { for { let i := 0 } lt(i, 4) { i := add(i, 1) } { if eq(i, x) { mstore(0, 0xdeadbeef) continue } revert(0x1c, 4) } }
        return r;
    }
}
