// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// (f) Revert data without a message. `require(c)` and `revert()` revert with empty data;
/// `require(c, "")` reverts with `Error("")` (measured on solc 0.8.35, legacy and via-IR).
contract Reverts {
    uint256 public x;

    function reqNoMsg(uint256 v) external {
        require(v < 10);
        x = v;
    }

    function reqEmptyMsg(uint256 v) external {
        require(v < 10, "");
        x = v;
    }

    function bareRevert(uint256 v) external {
        if (v >= 10) revert();
        x = v;
    }
}
