// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// (b) ERC-7201 namespaced storage: the root through the one-line assembly idiom, and a
/// mapping of a struct with packed fields, read and written.
contract Vault {
    error NullAmount();

    struct Position {
        uint128 amount;
        uint64 since;
        bool active;
    }

    /// @custom:storage-location erc7201:example.vault
    struct VaultStorage {
        uint256 total;
        mapping(address => Position) positions;
    }

    // An arbitrary namespace root (the importer and SolAST only need a constant slot).
    bytes32 private constant VAULT_LOCATION =
        0x2a1d1e8d2e8b55b7a4d6f9c38f0c7a4e3b8b4b1b3a7c4b2d1e0f9a8b7c6d5e00;

    function _vault() private pure returns (VaultStorage storage $) {
        assembly {
            $.slot := VAULT_LOCATION
        }
    }

    function total() external view returns (uint256) {
        return _vault().total;
    }

    function amountOf(address owner) external view returns (uint128) {
        return _vault().positions[owner].amount;
    }

    function open(address owner, uint256 amount, uint256 since) external {
        require(amount != 0, NullAmount());
        VaultStorage storage $ = _vault();
        $.positions[owner].amount = uint128(amount);
        $.positions[owner].since = uint64(since);
        $.positions[owner].active = true;
        $.total = $.total + amount;
    }
}
