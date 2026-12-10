// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// A small set of `uint32` values: a fixed array of values and a position mapping.
library U32Set {
    struct Set {
        uint256[4] _values;
        mapping(uint32 => uint256) _positions;
    }

    function contains(Set storage set, uint32 item) internal view returns (bool) {
        return set._positions[item] != 0;
    }
}

/// Struct members passed as `storage` arguments to an internal library function: a set at
/// word offset 0 of a namespaced root, and sets at word offsets 1 and 6 of a mapping entry
/// returned by an accessor.
contract Rostered {
    using U32Set for U32Set.Set;

    struct Group {
        address owner;
        uint64 created;
        U32Set.Set members;
        U32Set.Set banned;
    }

    /// @custom:storage-location erc7201:example.rostered
    struct RosterStorage {
        U32Set.Set global;
        mapping(uint32 => Group) groups;
    }

    // An arbitrary namespace root.
    bytes32 private constant ROSTER_LOCATION =
        0x5e6f7a8b9cadbecfd0e1f2031425364758697a8b9cadbecfd0e1f20314253600;

    function _roster() private pure returns (RosterStorage storage $) {
        assembly {
            $.slot := ROSTER_LOCATION
        }
    }

    function _group(uint32 id) private view returns (Group storage) {
        return _roster().groups[id];
    }

    function isGlobal(uint32 value) external view returns (bool) {
        return _roster().global.contains(value);
    }

    function isMember(uint32 id, uint32 value) external view returns (bool) {
        return _group(id).members.contains(value);
    }

    function isBanned(uint32 id, uint32 value) external view returns (bool) {
        return _group(id).banned.contains(value);
    }
}
