// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28 <=0.8.34;

/// Construct-generic fixtures for whole-struct storage copy and `delete`
/// when a struct contains `string` or `bytes` members alongside scalar/packed members.
contract StructStringCopy {
    struct Entry {
        address account;
        string text;
    }

    mapping(uint256 => Entry) internal entries;

    function move(uint256 from, uint256 to) external {
        entries[to] = entries[from];
        delete entries[from];
    }
}

contract StructStringCopyLayouts {
    bytes32 private constant RAW_SLOT =
        0x79b4402849e9301de01c1662e83cb9dc5a09a5206b5ed4de7429ce4e16d79900;

    struct PackedRecord {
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
        mapping(uint256 => PackedRecord) items;
        uint256 sentinel;
    }

    mapping(uint256 => PackedRecord) internal records;
    mapping(uint256 => mapping(uint256 => PackedRecord)) internal nestedRecords;
    PackedRecord internal topA;
    PackedRecord internal topB;
    mapping(uint256 => DynamicOnly) internal dynamicOnly;
    uint256 internal neighbor;

    function _raw() private pure returns (RawState storage $) {
        assembly ("memory-safe") {
            $.slot := RAW_SLOT
        }
    }

    function copyMapping(uint256 from, uint256 to) external {
        records[to] = records[from];
    }

    function copyMappingViaAlias(uint256 from, uint256 to) external {
        PackedRecord storage src = records[from];
        records[to] = src;
    }

    function moveMapping(uint256 from, uint256 to) external {
        records[to] = records[from];
        delete records[from];
    }

    function deleteMapping(uint256 k) external {
        delete records[k];
    }

    function copyNested(uint256 a1, uint256 b1, uint256 a2, uint256 b2) external {
        nestedRecords[a2][b2] = nestedRecords[a1][b1];
    }

    function deleteNested(uint256 a, uint256 b) external {
        delete nestedRecords[a][b];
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

    function copyDynamicOnly(uint256 from, uint256 to) external {
        dynamicOnly[to] = dynamicOnly[from];
    }

    function deleteDynamicOnly(uint256 k) external {
        delete dynamicOnly[k];
    }

    function copyRaw(uint256 from, uint256 to) external {
        RawState storage $ = _raw();
        $.items[to] = $.items[from];
    }

    function deleteRaw(uint256 k) external {
        RawState storage $ = _raw();
        delete $.items[k];
    }

    function copyCrossLayout(uint256 k) external {
        RawState storage $ = _raw();
        records[k] = $.items[k];
        topA = records[k];
        $.items[k + 1] = topA;
    }
}
