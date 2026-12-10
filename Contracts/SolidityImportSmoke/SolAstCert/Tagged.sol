// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// Fixed-size bytes returns (a `bytes4` selector chosen by a ternary, a `bytes32` constant behind
/// a modifier), a named return that falls through after a `require` with a custom error, and a
/// public helper called only for its check before a namespaced storage read.
contract Tagged {
    error NotSet(uint256 id);
    error WrongContext();

    struct Item {
        address token;
        uint8 decimals;
    }

    /// @custom:storage-location erc7201:example.tagged
    struct TaggedStorage {
        address admin;
        bool consuming;
        mapping(uint256 => Item) items;
    }

    // An arbitrary namespace root.
    bytes32 private constant TAGGED_LOCATION =
        0x1f2e3d4c5b6a79881f2e3d4c5b6a79881f2e3d4c5b6a79881f2e3d4c5b6a7900;

    bytes32 internal constant TAG_SLOT =
        0x0a1b2c3d4e5f60718293a4b5c6d7e8f90a1b2c3d4e5f60718293a4b5c6d7e8f9;

    address private immutable SELF = address(this);

    function _tagged() private pure returns (TaggedStorage storage $) {
        assembly {
            $.slot := TAGGED_LOCATION
        }
    }

    modifier onlyDirect() {
        _checkDirect();
        _;
    }

    function _checkDirect() internal view {
        if (address(this) != SELF) revert WrongContext();
    }

    function isConsuming() external view returns (bytes4) {
        TaggedStorage storage $ = _tagged();
        return $.consuming ? this.isConsuming.selector : bytes4(0);
    }

    function tagSlot() external view onlyDirect returns (bytes32) {
        return TAG_SLOT;
    }

    function _token(uint256 id) private view returns (address token) {
        token = _tagged().items[id].token;
    }

    function tokenOf(uint256 id) public view returns (address token) {
        token = _token(id);
        require(token != address(0), NotSet(id));
    }

    function decimalsOf(uint256 id) external view returns (uint8) {
        tokenOf(id);
        return _tagged().items[id].decimals;
    }
}
