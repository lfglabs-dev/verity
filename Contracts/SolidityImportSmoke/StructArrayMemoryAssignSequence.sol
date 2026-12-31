// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// `S[] calldata` converted to `S[] memory` where it initializes a local, is assigned to a named
// result or a local, or is returned: each conversion is a fresh copy.
contract StructArrayMemoryAssignFixture {
    struct Pair {
        uint64 id;
        uint256 stake;
    }

    struct Entry {
        uint32 id;
        uint16 kind;
        bytes payload;
    }

    struct Bundle {
        uint8 kind;
        Pair[] pairs;
    }

    uint256 private stored;

    function initialized(Pair[] calldata pairs, uint256 v) external pure returns (Pair[] memory) {
        Pair[] memory out = pairs;
        out[0].stake = v;
        return out;
    }

    // A named result replaced by the copy, then updated element by element.
    function named(Pair[] calldata pairs, uint256 by) external pure returns (Pair[] memory out) {
        out = pairs;
        for (uint256 i = 0; i < out.length; i++) {
            out[i].stake = out[i].stake + by;
        }
    }

    function returned(Pair[] calldata pairs) external pure returns (Pair[] memory) {
        return pairs;
    }

    function member(Bundle calldata bundle) external pure returns (Pair[] memory out) {
        out = bundle.pairs;
    }

    function initializedEntries(Entry[] calldata entries) external pure returns (Entry[] memory) {
        Entry[] memory out = entries;
        return out;
    }

    function returnedEntries(Entry[] calldata entries) external pure returns (Entry[] memory) {
        return entries;
    }

    function namedEntries(Entry[] calldata entries) external pure returns (Entry[] memory out) {
        out = entries;
    }

    // Two copies of one value: a write to one does not reach the other, nor the next element.
    function twice(Pair[] calldata pairs, uint256 v) external pure returns (uint256) {
        Pair[] memory a = pairs;
        Pair[] memory b = (pairs);
        a[0].stake = v;
        return a[0].stake ^ (a[1].stake << 1) ^ (b[0].stake << 2) ^ (b[1].stake << 3);
    }

    // The second assignment rebinds the variable to a second copy.
    function rebound(Pair[] calldata first, Pair[] calldata second)
        external pure returns (uint256, uint256)
    {
        Pair[] memory a = first;
        a[0].stake = 5;
        uint256 before = a.length * 1000 + a[0].stake;
        a = second;
        return (before, a.length * 1000 + a[0].id);
    }

    // The copy runs at its statement: a division before it fails first, one after it last.
    function ordered(uint256 x, Entry[] calldata entries, uint256 y) external pure returns (uint256) {
        uint256 before = 1000 / x;
        Entry[] memory out = entries;
        return before * 1000000 + out.length * 1000 + 1000 / y;
    }

    function change(uint256 x) external returns (uint256) {
        stored = x;
        return stored;
    }

    function fail() external pure {
        revert();
    }

    function read() external view returns (uint256) {
        return stored;
    }
}
