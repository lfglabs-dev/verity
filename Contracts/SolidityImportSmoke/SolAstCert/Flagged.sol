// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// Enum constants passed to a library helper, `uint32`-keyed mappings whose keys the importer
/// re-masks, a struct member after a fixed-size array, and a named `address` return that the
/// importer re-masks on return.
enum Kind {
    First,
    Second,
    Third,
    Fourth
}

library Bits {
    function has(uint256 word, Kind k) internal pure returns (bool) {
        return word & (uint256(1) << uint8(k)) != 0;
    }
}

contract Flagged {
    error Missing(uint256 id);

    struct Header {
        address owner;
        bool on;
        uint256[4] extra;
    }

    struct Entry {
        Header head;
        mapping(uint32 => uint256) bits;
    }

    /// @custom:storage-location erc7201:example.flagged
    struct FlaggedStorage {
        mapping(uint32 => Entry) entries;
        mapping(uint256 => address) owners;
    }

    // An arbitrary namespace root.
    bytes32 private constant FLAGGED_LOCATION =
        0x5b2e1d0c9f8e7d6c5b4a3f2e1d0c9b8a7f6e5d4c3b2a1f0e9d8c7b6a5f4e3d00;

    function _flagged() private pure returns (FlaggedStorage storage $) {
        assembly {
            $.slot := FLAGGED_LOCATION
        }
    }

    function _has(uint32 group, uint32 id, Kind k) private view returns (bool) {
        return Bits.has(_flagged().entries[group].bits[id], k);
    }

    function hasFirst(uint32 group, uint32 id) external view returns (bool) {
        return _has(group, id, Kind.First);
    }

    function hasFourth(uint32 group, uint32 id) external view returns (bool) {
        return _has(group, id, Kind.Fourth);
    }

    function ownerOf(uint256 id) external view returns (address owner) {
        owner = _flagged().owners[id];
        if (owner == address(0)) revert Missing(id);
    }
}
