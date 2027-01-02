// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Neighbours of `CalldataSliceConcatFixture` that stay rejected: slice bounds with an effect, and
/// a raw read of the free memory pointer after the result, which the model does not mirror.
contract CalldataSliceConcatRejections {
    uint256 internal n;

    function _bump() internal returns (uint256) {
        return ++n;
    }

    function boundCalls(bytes calldata b) external returns (bytes memory) {
        return bytes.concat(hex"01", b[_bump():]);
    }

    function boundAssigns(bytes calldata b, uint256 i) external pure returns (bytes memory) {
        return bytes.concat(b[i++:], b[i:]);
    }

    function freePointer(bytes calldata b) external pure returns (bytes memory r, uint256 p) {
        r = bytes.concat(b[2:]);
        assembly {
            p := mload(0x40)
        }
    }
}
