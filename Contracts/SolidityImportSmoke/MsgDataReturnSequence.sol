// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// `msg.data` as a value (#3017): returned as `bytes` directly, through an inlined
// `_msgData()` helper and under a state-writing modifier, and read as a length, a hash,
// an ABI / packed encoding, a memory copy, a slice and an event field, assigned to a named
// return and returned in a tuple.

abstract contract ContextBase {
    function _msgData() internal view virtual returns (bytes calldata) {
        return msg.data;
    }
}

contract MsgDataReturnFixture is ContextBase {
    uint256 private calls;
    uint256 private lastLength;
    event Seen(bytes data);

    modifier counted() {
        calls += 1;
        _;
        lastLength = msg.data.length;
    }

    function _memData() internal pure returns (bytes memory) {
        return msg.data;
    }

    function direct() external pure returns (bytes memory) { return msg.data; }
    function directCalldata() external pure returns (bytes calldata) { return msg.data; }
    function viaHelper() external view returns (bytes memory) { return _msgData(); }
    function viaMemHelper() external pure returns (bytes memory) { return _memData(); }
    function viaModifier() external counted returns (bytes memory) { return msg.data; }
    function helperModifier() external counted returns (bytes memory) { return _msgData(); }
    function length() external view returns (uint256) { return msg.data.length + _msgData().length; }
    function hashed() external pure returns (bytes32) { return keccak256(msg.data); }
    function hashedHelper() external view returns (bytes32) { return keccak256(_msgData()); }
    function hashedSlice() external pure returns (bytes32) { return keccak256(msg.data[4:]); }
    function sliceLength() external pure returns (uint256) {
        bytes calldata s = msg.data[4:];
        return s.length;
    }
    function encoded() external pure returns (bytes memory) { return abi.encode(msg.data); }
    function packed() external pure returns (bytes memory) { return abi.encodePacked(msg.data); }
    function localCopy() external pure returns (bytes memory) {
        bytes memory b = msg.data;
        return b;
    }
    function memLocalLength() external pure returns (uint256) {
        bytes memory b = msg.data;
        return b.length;
    }
    function namedAssign() external pure returns (bytes memory b) { b = msg.data; }
    function pair() external pure returns (bytes memory, uint256) { return (msg.data, 7); }
    function reassigned() external pure returns (uint256) {
        bytes memory b = msg.data;
        b = msg.data;
        return b.length;
    }
    function emitted() external counted { emit Seen(msg.data); }
    function read() external view returns (uint256, uint256) { return (calls, lastLength); }
}
