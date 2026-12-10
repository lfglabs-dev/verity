// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// (c) Internal helpers: a single-return helper, a void helper, and a helper with an
/// early `return`.
contract Helpers {
    uint256 public stored;
    uint256 public cap;

    function _double(uint256 x) internal pure returns (uint256) {
        return x * 2;
    }

    function _store(uint256 x) internal {
        stored = x;
    }

    function _clamp(uint256 x) internal view returns (uint256) {
        if (x > cap) {
            return cap;
        }
        return x;
    }

    function doubled(uint256 x) external pure returns (uint256) {
        return _double(x);
    }

    function put(uint256 x) external {
        _store(x);
    }

    function clamped(uint256 x) external view returns (uint256) {
        return _clamp(x);
    }

    function putClamped(uint256 x) external {
        uint256 y = _clamp(x);
        _store(y);
    }
}
