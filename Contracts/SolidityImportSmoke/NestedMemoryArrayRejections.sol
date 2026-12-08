// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

contract NestedMemoryArrayRejections {
    struct Item {
        uint256 x;
    }

    function threeDimParam(uint256[][][] memory a) external pure returns (uint256) {
        return a.length;
    }

    function threeDimReturn() external pure returns (uint256[][][] memory) {
        return new uint256[][][](1);
    }

    function _threeDimHelper() internal pure returns (uint256[][][] memory) {
        return new uint256[][][](1);
    }

    function threeDimHelperCall() external pure returns (uint256) {
        uint256[][][] memory w = _threeDimHelper();
        return w.length;
    }

    function calldataNestedParam(uint256[][] calldata a) external pure returns (uint256) {
        return a.length;
    }

    function calldataNestedReturn(uint256[][] calldata a) external pure returns (uint256[][] calldata) {
        return a;
    }

    function bytesNestedParam(bytes[][] memory a) external pure returns (uint256) {
        return a.length;
    }

    function structNestedParam(Item[][] memory a) external pure returns (uint256) {
        return a.length;
    }
}
