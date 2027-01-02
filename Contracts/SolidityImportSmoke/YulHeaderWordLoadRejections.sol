// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Neighbours of `YulHeaderWordLoadFixture` that stay rejected: bytes after the payload that solc
/// may have allocated to something else, and locals whose dirty word has no exact model.
contract YulHeaderWordLoadRejections {
    enum Mode {
        Off,
        On
    }

    function _raw(bytes memory p) internal pure returns (uint256 word) {
        assembly {
            word := mload(add(p, 2))
        }
    }

    // An empty `p` is followed by the length word of `q`.
    function notLast(bytes memory p, bytes memory q) external pure returns (uint256, uint256) {
        return (_raw(p), q.length);
    }

    // An empty `p` is followed by the encoding.
    function afterEncoding(bytes memory p) external pure returns (uint256, uint256) {
        bytes memory e = abi.encode(uint256(7));
        return (_raw(p), e.length);
    }

    // Nothing bounds the copy, and what follows it is not a parameter's fresh memory.
    function copied(bytes calldata p) external pure returns (uint256) {
        return _raw(p);
    }

    // One payload byte, two read.
    function oneByte(bytes1 x) external pure returns (uint256) {
        return _raw(abi.encodePacked(x));
    }

    // An ordinal out of range is a `Panic(0x21)` at some later uses only.
    function anEnum(bytes memory p) external pure returns (Mode e) {
        assembly {
            e := mload(add(p, 2))
        }
    }

    // Legacy code carries the dirty bits of an `address` through conversions.
    function anAddress(bytes memory p) external pure returns (bool) {
        address a;
        assembly {
            a := mload(add(p, 20))
        }
        return a == address(1);
    }
}
