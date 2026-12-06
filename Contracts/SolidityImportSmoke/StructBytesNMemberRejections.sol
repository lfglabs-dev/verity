// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// `bytesN` (N < 32) storage struct member shapes outside the #3105 slice.
contract StructBytesNMemberRejections {
    struct Packed {
        address account;
        bytes16 half;
        uint64 count;
    }

    mapping(uint256 => Packed) internal entries;

    // Compound assignment on a mapping struct member admits unsigned members only.
    function orHalf(uint256 k, bytes16 x) external {
        entries[k].half |= x;
    }

    // Whole-struct copy between mapping entries reads members through `paramType`.
    function copyEntry(uint256 from, uint256 to) external {
        entries[to] = entries[from];
    }

    // A `bytesN` mapping struct read into memory.
    function entryMemory(uint256 k) external view returns (bytes16) {
        Packed memory p = entries[k];
        return p.half;
    }
}
