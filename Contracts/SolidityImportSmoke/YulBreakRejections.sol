// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A loop that may `break` leaves through the loop's exit flag, so `switch` arms and `if` bodies
// after the jump are fenced off. A block that writes the zero slot or the free-memory pointer
// before a `break` and restores it only after therefore may not restore it at all on the breaking
// path, and the importer refuses that block rather than record a restoration the EVM may not
// perform.

contract ZeroSlotBreakC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly { for { let i := 0 } lt(i, 4) { i := add(i, 1) } { mstore(0x60, i) if eq(i, 2) { break } mstore(0x60, 0) } }
        return r;
    }
}

contract FreePointerBreakC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly { let p := mload(0x40) for { let i := 0 } lt(i, 4) { i := add(i, 1) } { mstore(0x40, 0x80) if eq(i, 2) { break } mstore(0x40, p) } }
        return r;
    }
}

contract UnboundedBreakLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly { for { let i := 0 } 1 { i := add(i, 1) } { if eq(i, x) { break } r := add(r, 1) } }
        return r;
    }
}
