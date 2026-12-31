// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A user function named `blockhash` is an ordinary function, not the global builtin.
contract BlockHashShadowSequence {
    function hashOf(uint256 n) external view returns (bytes32) {
        return blockhash(n);
    }

    function packed(uint256 n) external view returns (bytes memory) {
        return abi.encodePacked(blockhash(n), n);
    }

    function blockhash(uint256 n) internal view returns (bytes32) {
        return bytes32(n + block.number);
    }
}
