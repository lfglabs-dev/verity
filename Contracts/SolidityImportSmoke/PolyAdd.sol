// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

contract PolyAdd {
    uint256 constant Q = 8380417;

    function add(uint256[] memory a, uint256[] memory b) internal pure returns (uint256[] memory c) {
        c = new uint256[](a.length);
        for (uint256 i = 0; i < a.length; i++) {
            c[i] = addmod(a[i], b[i], Q);
        }
    }

    function addVec(uint256[][] memory a, uint256[][] memory b) external pure returns (uint256[][] memory c) {
        c = new uint256[][](a.length);
        for (uint256 i = 0; i < a.length; i++) {
            c[i] = add(a[i], b[i]);
        }
    }
}
