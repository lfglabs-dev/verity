// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Located fail-closed rejection fixtures for unsupported whole-struct layouts
/// containing `string`/`bytes` members.
contract StructStringCopyRejections {
    bytes32 private constant RAW_SLOT =
        0x79b4402849e9301de01c1662e83cb9dc5a09a5206b5ed4de7429ce4e16d79900;

    struct WithMapping {
        string text;
        mapping(uint256 => uint256) inner;
    }

    struct WithDynArray {
        string text;
        uint256[] items;
    }

    struct WithOpaque {
        string text;
        int128[] opaqueItems;
    }

    struct WithFixedArray {
        string text;
        uint256[2] fixedItems;
    }

    struct Plain {
        address account;
        string text;
    }

    struct RawWithFixed {
        string text;
        uint256[4] gap;
    }

    struct RawContainer {
        mapping(uint256 => RawWithFixed) items;
    }

    mapping(uint256 => WithMapping) internal withMappings;
    mapping(uint256 => WithDynArray) internal withDynArrays;
    mapping(uint256 => WithOpaque) internal withOpaques;
    mapping(uint256 => WithFixedArray) internal withFixedArrays;
    mapping(uint256 => Plain) internal plains;

    function _raw() private pure returns (RawContainer storage $) {
        assembly ("memory-safe") {
            $.slot := RAW_SLOT
        }
    }

    function deleteWithMapping(uint256 k) external {
        delete withMappings[k];
    }

    function copyWithDynArray(uint256 from, uint256 to) external {
        withDynArrays[to] = withDynArrays[from];
    }

    function deleteWithDynArray(uint256 k) external {
        delete withDynArrays[k];
    }

    function copyWithOpaque(uint256 from, uint256 to) external {
        withOpaques[to] = withOpaques[from];
    }

    function deleteWithOpaque(uint256 k) external {
        delete withOpaques[k];
    }

    function copyWithFixedArray(uint256 from, uint256 to) external {
        withFixedArrays[to] = withFixedArrays[from];
    }

    function deleteWithFixedArray(uint256 k) external {
        delete withFixedArrays[k];
    }

    function assignMemoryLiteral(uint256 k) external {
        plains[k] = Plain(address(1), "hi");
    }

    function readToMemory(uint256 k) external view returns (address) {
        Plain memory p = plains[k];
        return p.account;
    }

    function copyRawWithFixed(uint256 from, uint256 to) external {
        RawContainer storage $ = _raw();
        $.items[to] = $.items[from];
    }

    function deleteRawWithFixed(uint256 k) external {
        RawContainer storage $ = _raw();
        delete $.items[k];
    }
}
