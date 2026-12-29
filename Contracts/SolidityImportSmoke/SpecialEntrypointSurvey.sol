// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

/// Regression fixtures for `verity-import-check` discovery of unsupported special entrypoints
/// (typed `fallback(bytes calldata) returns (bytes memory)` and `receive()`).
contract TypedFallbackSurvey {
    fallback(bytes calldata data) external returns (bytes memory) {
        return data;
    }

    function id(uint256 x) external pure returns (uint256) {
        return x;
    }
}

contract TypedFallbackOnlySurvey {
    fallback(bytes calldata data) external returns (bytes memory) {
        return data;
    }
}

contract ReceiveSurvey {
    receive() external payable {}

    function id(uint256 x) external pure returns (uint256) {
        return x;
    }
}
