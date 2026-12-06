// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// The `#3105` reproduction: `bytes16` members of an ERC-7201 namespaced storage struct reached
// through an inline-assembly `.slot :=` pointer, packed into one slot after an `address`.
contract PackedLayout {
    /// @custom:storage-location erc7201:example.layout
    struct Layout {
        address owner;
        bytes16 keyHi;
        bytes16 keyLo;
        bool flag;
    }

    bytes32 private constant SLOT = 0x6c2ab3d9d1c6f1a8e3a0d6e4a2f1c0b9a8e7d6c5b4a3f2e1d0c9b8a7f6e5d400;

    function _layout() private pure returns (Layout storage l) {
        assembly {
            l.slot := SLOT
        }
    }

    function setKey(bytes32 hi, bytes32 lo) external {
        Layout storage l = _layout();
        l.keyHi = bytes16(hi);
        l.keyLo = bytes16(lo);
    }

    function key() external view returns (bytes32, bytes32) {
        Layout storage l = _layout();
        return (bytes32(l.keyHi), bytes32(l.keyLo));
    }
}

// `bytes1` / `bytes4` / `bytes16` / `bytes31` members beside `address`, `bool` and `uint64`
// neighbours, in top-level, mapping and 2-key mapping storage structs.
contract StructBytesNLayouts {
    struct Packed {
        address account;
        bytes4 tag;
        bool flag;
        uint64 count;
        bytes1 marker;
        bytes16 half;
        bytes31 wide;
    }

    Packed internal top;
    mapping(uint256 => Packed) internal entries;
    mapping(address => mapping(uint256 => Packed)) internal nested;

    function setTop(bytes32 x) external {
        top.tag = bytes4(x);
        top.marker = bytes1(x);
        top.half = bytes16(x);
        top.wide = bytes31(x);
    }

    function setEntry(uint256 k, bytes32 x) external {
        entries[k].half = bytes16(x);
        entries[k].wide = bytes31(x);
    }

    function setNested(uint256 k, bytes16 x) external {
        nested[msg.sender][k].half = x;
    }

    function deleteTopHalf() external {
        delete top.half;
    }

    function topHalf() external view returns (bytes32) {
        return bytes32(top.half);
    }

    function entryWide(uint256 k) external view returns (bytes31) {
        return entries[k].wide;
    }

    function nestedHalf(uint256 k) external view returns (bytes16) {
        return nested[msg.sender][k].half;
    }
}
