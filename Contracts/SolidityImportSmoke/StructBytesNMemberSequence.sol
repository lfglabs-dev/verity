// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// `bytesN` (N < 32) members of storage structs (#3105): reads and writes through ERC-7201
// `.slot :=` pointers, top-level, mapping and 2-key mapping structs, packed beside `address`,
// `bool` and `uint64` members, with dirty neighbour bits, member `delete`, whole-struct
// `delete`, compound bitwise assignment and `bytesN` <-> `bytes32` conversions. Whole-struct
// `delete` over dirty padding bits: via-IR zeroes every struct word, legacy only member lanes.
contract StructBytesNMemberFixture {
    /// @custom:storage-location erc7201:example.layout
    struct Layout {
        address owner;
        bytes16 keyHi;
        bytes16 keyLo;
        bool flag;
    }

    struct Packed {
        address account;
        bytes4 tag;
        bool flag;
        uint64 count;
        bytes1 marker;
        bytes16 half;
        bytes31 wide;
    }

    // A packed scalar struct without `bytesN` members: 23 padding bytes in its only word.
    struct Plain {
        uint64 amount;
        bool active;
    }

    Packed internal top;
    mapping(uint256 => Packed) internal entries;
    mapping(address => mapping(uint256 => Packed)) internal nested;
    Plain internal plainTop;
    mapping(uint256 => Plain) internal plainEntries;

    bytes32 private constant LAYOUT_SLOT = 0x6c2ab3d9d1c6f1a8e3a0d6e4a2f1c0b9a8e7d6c5b4a3f2e1d0c9b8a7f6e5d400;
    bytes32 private constant PACKED_SLOT = 0x1f00000000000000000000000000000000000000000000000000000000000000;

    function _layout() private pure returns (Layout storage l) {
        assembly {
            l.slot := LAYOUT_SLOT
        }
    }

    function _packed() private pure returns (Packed storage p) {
        assembly {
            p.slot := PACKED_SLOT
        }
    }

    function seedWord(uint256 slot, uint256 value) external {
        assembly {
            sstore(slot, value)
        }
    }

    function readWord(uint256 slot) external view returns (uint256 value) {
        assembly {
            value := sload(slot)
        }
    }

    // ERC-7201 layout (the #3105 shape).
    function setKey(bytes32 hi, bytes32 lo) external {
        Layout storage l = _layout();
        l.keyHi = bytes16(hi);
        l.keyLo = bytes16(lo);
    }

    function key() external view returns (bytes32, bytes32) {
        Layout storage l = _layout();
        return (bytes32(l.keyHi), bytes32(l.keyLo));
    }

    function setOwnerFlag(address owner, bool flag) external {
        Layout storage l = _layout();
        l.owner = owner;
        l.flag = flag;
    }

    function deleteKeyHi() external {
        delete _layout().keyHi;
    }

    function orKeyLo(bytes32 x) external {
        _layout().keyLo |= bytes16(x);
    }

    function keyHiEquals(bytes16 x) external view returns (bool) {
        return _layout().keyHi == x;
    }

    function requireKeyHi(bytes16 x) external view {
        require(_layout().keyHi == x, "key");
    }

    // ERC-7201 pointer to a struct with `bytes1` / `bytes4` / `bytes16` / `bytes31` members.
    function setRaw(bytes32 x, uint64 count) external {
        Packed storage p = _packed();
        p.tag = bytes4(x);
        p.marker = bytes1(x);
        p.count = count;
        p.half = bytes16(x << 64);
        p.wide = bytes31(x);
    }

    function setRawWide(bytes31 x) external {
        _packed().wide = x;
    }

    function xorRawTag(bytes4 x) external {
        _packed().tag ^= x;
    }

    function shiftRawHalf(uint8 n) external {
        _packed().half <<= n;
    }

    function andRawMarker(bytes1 x) external {
        _packed().marker &= x;
    }

    function deleteRawWide() external {
        delete _packed().wide;
    }

    function raw() external view returns (bytes4, bytes1, uint64, bytes16, bytes31, bool) {
        Packed storage p = _packed();
        return (p.tag, p.marker, p.count, p.half, p.wide, p.flag);
    }

    // Top-level, mapping and 2-key mapping structs.
    function setTop(bytes32 x, address account) external {
        top.account = account;
        top.tag = bytes4(x);
        top.marker = bytes1(x);
        top.half = bytes16(x);
        top.wide = bytes31(x);
    }

    function setTopHalf(bytes16 x) external {
        top.half = x;
    }

    function deleteTopHalf() external {
        delete top.half;
    }

    function deleteTop() external {
        delete top;
    }

    function topView() external view returns (bytes4, bytes1, bytes16, bytes31, address) {
        return (top.tag, top.marker, top.half, top.wide, top.account);
    }

    function setEntry(uint256 k, bytes32 x, uint64 count) external {
        entries[k].count = count;
        entries[k].half = bytes16(x);
        entries[k].wide = bytes31(x);
        entries[k].marker = bytes1(x << 8);
    }

    function setEntryTag(uint256 k, bytes4 x) external {
        entries[k].tag = x;
    }

    function deleteEntry(uint256 k) external {
        delete entries[k];
    }

    function deleteEntryWide(uint256 k) external {
        delete entries[k].wide;
    }

    function entryView(uint256 k) external view returns (bytes32, bytes32, bytes1, bytes4, uint64) {
        return (bytes32(entries[k].half), bytes32(entries[k].wide), entries[k].marker,
            entries[k].tag, entries[k].count);
    }

    function entryHalfEquals(uint256 k, bytes16 x) external view returns (bool) {
        return entries[k].half == x;
    }

    function setNested(uint256 k, bytes16 x, bytes4 t) external {
        nested[msg.sender][k].half = x;
        nested[msg.sender][k].tag = t;
    }

    function nestedView(uint256 k) external view returns (bytes16, bytes4) {
        return (nested[msg.sender][k].half, nested[msg.sender][k].tag);
    }

    function deleteNested(uint256 k) external {
        delete nested[msg.sender][k];
    }

    function setPlain(uint64 amount, bool active) external {
        plainTop.amount = amount;
        plainTop.active = active;
    }

    function setPlainEntry(uint256 k, uint64 amount, bool active) external {
        plainEntries[k] = Plain(amount, active);
    }

    function deletePlain() external {
        delete plainTop;
    }

    function deletePlainEntry(uint256 k) external {
        delete plainEntries[k];
    }

    function plainView(uint256 k) external view returns (uint64, bool, uint64, bool) {
        return (plainTop.amount, plainTop.active, plainEntries[k].amount, plainEntries[k].active);
    }
}
