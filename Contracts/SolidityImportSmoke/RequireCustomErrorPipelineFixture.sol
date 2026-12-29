// SPDX-License-Identifier: MIT
pragma solidity >=0.8.26;

/// `require(bool, Error)`: via-IR since solc 0.8.26, legacy since 0.8.27.
contract RequireCustomErrorPipelineFixture {
    error TooSmall(uint256 got);

    uint256 public last;

    function put(uint256 v) external returns (uint256) {
        require(v > 1, TooSmall(v));
        last = v;
        return v;
    }
}
