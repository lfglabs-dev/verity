// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// (e) Events and exits for the direct checker: indexed and non-indexed value-type event
/// parameters, a `bool` (from a comparison) and narrow `uint` parameters, an event after a storage write that can
/// revert, empty `revert()`, `require` with a message, `revert` with a string, and `assert`.
/// (The importer rejects anonymous events.)
contract Notices {
    event Moved(address indexed from, address indexed to, uint256 amount);
    event Flagged(bool on, uint64 epoch);
    event Tagged(uint8 indexed tag, uint256 value);

    error InvalidOwner(address owner);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    uint256 public total;

    /// @custom:storage-location erc7201:example.notices
    struct SpenderLimits {
        mapping(address => mapping(address => uint256)) allowance;
    }

    // An arbitrary namespace root.
    bytes32 private constant ALLOWANCES_LOCATION =
        0x3a7b1c2d4e5f60718293a4b5c6d7e8f90a1b2c3d4e5f60718293a4b5c6d7e800;

    function _allowances() private pure returns (SpenderLimits storage $) {
        assembly {
            $.slot := ALLOWANCES_LOCATION
        }
    }

    /// A `bool` callee parameter from a literal, a custom error with a literal argument, a nested
    /// mapping write and a conditional event.
    function _approve(address owner, address spender, uint256 value, bool emitEvent) internal {
        if (owner == address(0)) revert InvalidOwner(address(0));
        _allowances().allowance[owner][spender] = value;
        if (emitEvent) emit Approval(owner, spender, value);
    }

    function approve(address spender, uint256 value) external {
        _approve(msg.sender, spender, value, true);
    }

    function move(address to, uint256 amount) external {
        emit Moved(msg.sender, to, amount);
    }

    function flag(uint64 epoch) external {
        emit Flagged(epoch > 5, epoch);
    }

    function tag(uint8 t, uint256 value) external {
        emit Tagged(t, value);
    }

    function add(uint256 amount) external {
        total = total + amount;
        emit Moved(msg.sender, address(this), amount);
    }

    function nothing() external pure {
        revert();
    }

    function needs(uint256 a) external pure {
        require(a > 1, "too small");
    }

    function never() external pure {
        revert("nope");
    }

    function sure(uint256 a) external pure {
        assert(a != 3);
    }
}
