// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28 <=0.8.34;

library StorageSlot {
    struct StringSlot {
        string value;
    }

    struct BytesSlot {
        bytes value;
    }

    function getStringSlot(bytes32 slot) internal pure returns (StringSlot storage r) {
        assembly ("memory-safe") {
            r.slot := slot
        }
    }

    function getBytesSlot(bytes32 slot) internal pure returns (BytesSlot storage r) {
        assembly ("memory-safe") {
            r.slot := slot
        }
    }
}

/// Construct-generic stateful differential fixture for whole-struct storage copy
/// and `delete` with `string`/`bytes` members alongside packed scalars, dirty
/// storage padding words, cross-layout copies, and ERC-7201 raw-slot structs.
contract StructStringCopyDeleteFixture {
    bytes32 private constant RAW_SLOT =
        0x79b4402849e9301de01c1662e83cb9dc5a09a5206b5ed4de7429ce4e16d79900;

    struct Entry {
        address account;
        uint8 flags;
        bool active;
        string text;
        bytes payload;
        uint64 tail;
    }

    struct DynamicOnly {
        string label;
        bytes data;
    }

    struct RawState {
        mapping(uint256 => Entry) items;
        uint256 sentinel;
    }

    mapping(uint256 => Entry) internal entries;                        // slot 0
    mapping(uint256 => mapping(uint256 => Entry)) internal nested;     // slot 1
    mapping(uint256 => DynamicOnly) internal dynamicOnly;              // slot 2
    Entry internal topA;                                               // slots 3..6
    Entry internal topB;                                               // slots 7..10
    uint8 internal smallNeighbor;                                      // slot 11
    uint256 internal neighborSentinel;                                 // slot 12
    uint256 internal cursor;                                           // slot 13

    function _raw() private pure returns (RawState storage $) {
        assembly ("memory-safe") {
            $.slot := RAW_SLOT
        }
    }

    function _entryBaseSlot(uint256 k) private pure returns (uint256 slot) {
        assembly ("memory-safe") {
            mstore(0x00, k)
            mstore(0x20, 0)
            slot := keccak256(0x00, 0x40)
        }
    }

    function _dataSlot(uint256 headerSlot) private pure returns (uint256 slot) {
        assembly ("memory-safe") {
            mstore(0x00, headerSlot)
            slot := keccak256(0x00, 0x20)
        }
    }

    function _sload(uint256 slot) private view returns (uint256 val) {
        assembly ("memory-safe") {
            val := sload(slot)
        }
    }

    function _sstore(uint256 slot, uint256 val) private {
        assembly ("memory-safe") {
            sstore(slot, val)
        }
    }

    function seedWord(uint256 slot, uint256 val) external {
        _sstore(slot, val);
    }

    function readWord(uint256 slot) external view returns (uint256) {
        return _sload(slot);
    }

    function seedStringAt(uint256 slot, string calldata text) external {
        StorageSlot.getStringSlot(bytes32(slot)).value = text;
    }

    function seedBytesAt(uint256 slot, bytes calldata payload) external {
        StorageSlot.getBytesSlot(bytes32(slot)).value = payload;
    }

    function seedEntry(
        uint256 k,
        address account,
        uint8 flags,
        bool active,
        string calldata text,
        bytes calldata payload,
        uint64 tail,
        uint256 sentinel
    ) external {
        entries[k].account = account;
        entries[k].flags = flags;
        entries[k].active = active;
        entries[k].tail = tail;
        uint256 base = _entryBaseSlot(k);
        StorageSlot.getStringSlot(bytes32(base + 1)).value = text;
        StorageSlot.getBytesSlot(bytes32(base + 2)).value = payload;
        smallNeighbor = uint8(sentinel);
        neighborSentinel = sentinel;
    }

    function copyEntry(uint256 from, uint256 to) external {
        entries[to] = entries[from];
    }

    function copyEntryViaAlias(uint256 from, uint256 to) external {
        Entry storage src = entries[from];
        entries[to] = src;
    }

    function moveEntry(uint256 from, uint256 to) external {
        entries[to] = entries[from];
        delete entries[from];
    }

    function deleteEntry(uint256 k) external {
        delete entries[k];
    }

    function copyNested(uint256 a1, uint256 b1, uint256 a2, uint256 b2) external {
        nested[a2][b2] = nested[a1][b1];
    }

    function deleteNested(uint256 a, uint256 b) external {
        delete nested[a][b];
    }

    function copyDynamicOnly(uint256 from, uint256 to) external {
        dynamicOnly[to] = dynamicOnly[from];
    }

    function deleteDynamicOnly(uint256 k) external {
        delete dynamicOnly[k];
    }

    function setCursor(uint256 v) external {
        cursor = v;
    }

    function copyLhsPostInc() external {
        dynamicOnly[cursor++] = dynamicOnly[cursor];
    }

    function seedTopFromEntry(uint256 k) external {
        topA = entries[k];
    }

    function copyTop() external {
        topB = topA;
    }

    function selfCopyTop() external {
        topA = topA;
    }

    function deleteTop() external {
        delete topA;
    }

    function copyTopBToEntry(uint256 k) external {
        entries[k] = topB;
    }

    function nestedToRaw(uint256 a, uint256 b, uint256 k) external {
        RawState storage $ = _raw();
        $.items[k] = nested[a][b];
    }

    function rawToNested(uint256 k, uint256 a, uint256 b) external {
        RawState storage $ = _raw();
        nested[a][b] = $.items[k];
    }

    function seedRaw(
        uint256 k,
        address account,
        uint8 flags,
        bool active,
        string calldata text,
        bytes calldata payload,
        uint64 tail,
        uint256 sentinel
    ) external {
        RawState storage $ = _raw();
        $.items[k].account = account;
        $.items[k].flags = flags;
        $.items[k].active = active;
        $.items[k].text = text;
        $.items[k].payload = payload;
        $.items[k].tail = tail;
        $.sentinel = sentinel;
    }

    function copyRaw(uint256 from, uint256 to) external {
        RawState storage $ = _raw();
        $.items[to] = $.items[from];
    }

    function deleteRaw(uint256 k) external {
        RawState storage $ = _raw();
        delete $.items[k];
    }

    function corruptAndDelete(uint256 k) external {
        uint256 base = _entryBaseSlot(k);
        // Corrupt header: out-of-place bit = 1 with length = 2 (< 32) triggers Panic(0x22).
        _sstore(base + 1, 5);
        delete entries[k];
    }

    function inspectEntry(uint256 k)
        external
        view
        returns (
            uint256 scalarPack,
            uint256 textLen,
            bytes32 textHash,
            uint256 payloadLen,
            bytes32 payloadHash,
            uint256 sentinel
        )
    {
        uint256 base = _entryBaseSlot(k);
        string storage s = StorageSlot.getStringSlot(bytes32(base + 1)).value;
        bytes storage b = StorageSlot.getBytesSlot(bytes32(base + 2)).value;
        scalarPack =
            uint256(uint160(entries[k].account)) ^
            (uint256(entries[k].flags) << 160) ^
            (entries[k].active ? (uint256(1) << 168) : 0) ^
            (uint256(entries[k].tail) << 176);
        textLen = bytes(s).length;
        textHash = keccak256(bytes(s));
        payloadLen = b.length;
        payloadHash = keccak256(b);
        sentinel = neighborSentinel ^ (uint256(smallNeighbor) << 248);
    }

    function inspectEntryTails(uint256 k)
        external
        view
        returns (
            uint256 textTail0,
            uint256 textTail1,
            uint256 textTail2,
            uint256 textTail3
        )
    {
        uint256 dSlot = _dataSlot(_entryBaseSlot(k) + 1);
        textTail0 = _sload(dSlot);
        textTail1 = _sload(dSlot + 1);
        textTail2 = _sload(dSlot + 2);
        textTail3 = _sload(dSlot + 3);
    }

    function inspectRaw(uint256 k)
        external
        view
        returns (
            uint256 scalarPack,
            uint256 textLen,
            bytes32 textHash,
            uint256 payloadLen,
            bytes32 payloadHash,
            uint256 sentinel
        )
    {
        RawState storage $ = _raw();
        scalarPack =
            uint256(uint160($.items[k].account)) ^
            (uint256($.items[k].flags) << 160) ^
            ($.items[k].active ? (uint256(1) << 168) : 0) ^
            (uint256($.items[k].tail) << 176);
        textLen = bytes($.items[k].text).length;
        textHash = keccak256(bytes($.items[k].text));
        payloadLen = $.items[k].payload.length;
        payloadHash = keccak256($.items[k].payload);
        sentinel = $.sentinel;
    }
}
