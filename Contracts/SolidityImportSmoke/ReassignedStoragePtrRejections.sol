// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// Negative controls for elided tuple components and reassigned storage pointer locals.
struct Item {
    uint256 x;
    address y;
}

struct Outer {
    uint256 z;
}

contract ReassignedStoragePtrRejections {
    mapping(uint256 => Item) internal map;
    mapping(uint256 => Item) internal otherMap;
    Outer internal one;
    Outer internal two;
    uint256 internal stamp;

    function pair(uint256 x) internal pure returns (bool, bytes memory) {
        return (x > 1, abi.encode(x));
    }

    function elidedBytesDecl(uint256 x) external returns (uint256) {
        (bool ok, ) = pair(x);
        return ok ? 1 : 0;
    }

    function elidedBytesAssign(uint256 x) external returns (uint256) {
        bool ok;
        (ok, ) = pair(x);
        return ok ? 1 : 0;
    }

    function mismatchedRoot(uint256 a, uint256 b) external returns (uint256) {
        Item storage p = map[a];
        p = otherMap[b];
        p.x = 1;
        return p.x;
    }

    function stateVarRoot(uint256 a) external returns (uint256) {
        Outer storage p = one;
        p = two;
        p.z = a;
        return p.z;
    }

    mapping(uint256 => mapping(uint256 => Item)) internal rows;
    mapping(uint256 => mapping(uint256 => Item)) internal otherRows;

    function mismatchedMappingRoot(uint256 a, uint256 b) external returns (uint256) {
        mapping(uint256 => Item) storage row = rows[a];
        row = otherRows[b];
        row[0].x = 1;
        return row[0].x;
    }
}
