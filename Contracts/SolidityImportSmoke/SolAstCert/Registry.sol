// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// (d) Read paths for the direct checker: an accessor returning a storage pointer into a
/// nested mapping of structs, members after a nested struct, a bool helper over a narrow
/// configuration word (bitwise `&`, `!=`, a constant), an immutable, a `msg.sender` helper,
/// and a narrowing conversion.
contract Registry {
    struct Limits {
        uint64 created;
        uint64 cap;
        bool active;
    }

    struct Account {
        Limits limits;
        uint128 balance;
        uint16 flags;
        bool frozen;
    }

    /// @custom:storage-location erc7201:example.registry
    struct RegistryStorage {
        uint256 count;
        mapping(uint256 => mapping(address => Account)) accounts;
        uint16 config;
    }

    // An arbitrary namespace root.
    bytes32 private constant REGISTRY_LOCATION =
        0x3a1f0c9e8d7b6a5f4e3d2c1b0a9f8e7d6c5b4a3f2e1d0c9b8a7f6e5d4c3b2a00;

    uint16 private constant HALT_MASK = 1 << 0;

    address private immutable OWNER;

    constructor(address owner_) {
        OWNER = owner_;
    }

    function _registry() private pure returns (RegistryStorage storage $) {
        assembly {
            $.slot := REGISTRY_LOCATION
        }
    }

    function _account(uint256 group, address who) private view returns (Account storage) {
        return _registry().accounts[group][who];
    }

    function _isPaused(uint16 config) private pure returns (bool) {
        return config & HALT_MASK != 0;
    }

    function _sender() internal view returns (address) {
        return msg.sender;
    }

    function balanceOf(uint256 group, address who) external view returns (uint128) {
        return _account(group, who).balance;
    }

    function isActive(uint256 group, address who) external view returns (bool) {
        return _account(group, who).limits.active;
    }

    function myFlags(uint256 group) external view returns (uint16) {
        return _account(group, _sender()).flags;
    }

    function isPaused() external view returns (bool) {
        return _isPaused(_registry().config);
    }

    function owner() external view returns (address) {
        return OWNER;
    }

    function low(uint256 x) external pure returns (uint64) {
        return uint64(x);
    }
}
