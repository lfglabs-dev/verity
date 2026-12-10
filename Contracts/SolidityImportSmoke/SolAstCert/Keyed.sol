// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// A small set keyed by `bytes32` values, wrapped for `address` keys via
/// `bytes32(uint256(uint160(value)))`.
library AddrSet {
    struct Set {
        bytes32[] _values;
        mapping(bytes32 => uint256) _positions;
    }

    struct AddressSet {
        Set _inner;
    }

    function _contains(Set storage set, bytes32 value) private view returns (bool) {
        return set._positions[value] != 0;
    }

    function contains(AddressSet storage set, address value) internal view returns (bool) {
        return _contains(set._inner, bytes32(uint256(uint160(value))));
    }
}

/// Exercises `bytes32`-keyed set membership, narrowing cast mapping keys, two-value tuple
/// returns, and zero-literal parameter cleanups across internal calls.
contract Keyed {
    using AddrSet for AddrSet.AddressSet;

    struct SlotEntry {
        uint16 first;
        uint16 second;
    }

    /// @custom:storage-location erc7201:example.keyed
    struct KeyedStorage {
        AddrSet.AddressSet enabled;
        mapping(uint32 => mapping(address => SlotEntry)) entries;
        mapping(address => mapping(address => uint256)) notes;
        mapping(bytes32 => bool) tags;
    }

    event NoteSet(address indexed owner, address indexed actor, uint256 value);

    bytes32 private constant KEYED_LOCATION =
        0x4a5b6c7d8e9fa0b1c2d3e4f5061728394a5b6c7d8e9fa0b1c2d3e4f506172800;

    function _store() private pure returns (KeyedStorage storage $) {
        assembly {
            $.slot := KEYED_LOCATION
        }
    }

    function isEnabled(address who) external view returns (bool) {
        return _store().enabled.contains(who);
    }

    function _narrow(uint256 id) private pure returns (uint32) {
        if (id > type(uint32).max) revert();
        return uint32(id);
    }

    function pairOf(uint256 id, address who) external view returns (uint16 a, uint16 b) {
        KeyedStorage storage $ = _store();
        uint32 k = _narrow(id);
        return ($.entries[k][who].first, $.entries[k][who].second);
    }

    function _setNote(address owner, address actor, uint256 value) private {
        KeyedStorage storage $ = _store();
        if (owner == address(0)) revert();
        $.notes[owner][actor] = value;
        emit NoteSet(owner, actor, value);
    }

    function clearNote(address owner) external {
        _setNote(owner, msg.sender, 0);
    }

    function _tagKey(uint256 id, address who) private pure returns (bytes32) {
        return keccak256(abi.encode(id, who));
    }

    function hasTag(uint256 id, address who) external view returns (bool) {
        bytes32 k = _tagKey(id, who);
        return _store().tags[k];
    }

    function _setTag(uint256 id, address who, bool flag) private {
        bytes32 k = _tagKey(id, who);
        _store().tags[k] = flag;
    }

    function clearTag(uint256 id, address who) external {
        _setTag(id, who, false);
    }

    function version() external pure returns (string memory) {
        return "1.0.0";
    }
}
