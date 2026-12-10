// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// Exercises two-value internal returns, custom error argument preludes (`require` and `revert`),
/// 1-bit `!= 0` elision with logical negation, and void internal calls inside `unchecked`.
contract Paired {
    struct Flags {
        bool first;
        bool second;
    }

    /// @custom:storage-location erc7201:example.paired
    struct PairedStorage {
        uint16 mode;
        mapping(uint256 => Flags) flags;
        mapping(uint256 => uint256) values;
    }

    error OutOfRange(uint256 got, uint256 masked);
    error ModeLocked(uint256 masked);

    bytes32 private constant PAIRED_LOCATION =
        0x5a6b7c8d9e0fa1b2c3d4e5f60718293a4b5c6d7e8f9a0b1c2d3e4f5a6b7c8d00;

    function _store() private pure returns (PairedStorage storage $) {
        assembly {
            $.slot := PAIRED_LOCATION
        }
    }

    function _getFlags(uint256 id) private view returns (bool a, bool b) {
        Flags storage f = _store().flags[id];
        return (f.first, f.second);
    }

    function pairFlags(uint256 id) external view returns (bool lo, bool hi) {
        return _getFlags(id);
    }

    function checkBound(uint256 x) external pure returns (uint256) {
        require(x < 100, OutOfRange(x, x & 0xff));
        return x;
    }

    function _isLocked() private view returns (bool) {
        return (_store().mode & 1) != 0;
    }

    function guardActive(uint256 x) external view returns (uint256) {
        require(!_isLocked(), ModeLocked(x & 0xff));
        if (x == 0) {
            revert OutOfRange(x, x & 0xff);
        }
        return x;
    }

    function _setVal(uint256 id, uint256 v) private {
        _store().values[id] = v;
    }

    function uncheckedWrite(uint256 id, uint256 v) external {
        unchecked {
            _setVal(id, v);
        }
    }
}
