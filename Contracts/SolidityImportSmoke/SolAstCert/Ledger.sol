// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// (c) State-changing code for the direct checker: local variables, internal calls (with and
/// without return values), `msg.sender`, comparisons and checked subtraction, custom-error
/// reverts, storage writes through an ERC-7201 root (mapping entries, compound assignment,
/// packed lanes) and an event.
contract Ledger {
    error Insufficient(uint256 have, uint256 want);
    error NullAmount();

    event Moved(address indexed from, address indexed to, uint256 amount);

    /// @custom:storage-location erc7201:example.ledger
    struct LedgerStorage {
        uint256 supply;
        mapping(address => uint256) balances;
        uint64 epoch;
        bool frozen;
    }

    // An arbitrary namespace root.
    bytes32 private constant LEDGER_LOCATION =
        0x5d2e6bfa1c3a49e7f1d0c8b7a6e5d4c3b2a19087f6e5d4c3b2a1908f7e6d5c00;

    function _ledger() private pure returns (LedgerStorage storage $) {
        assembly {
            $.slot := LEDGER_LOCATION
        }
    }

    function _balance(address who) internal view returns (uint256) {
        return _ledger().balances[who];
    }

    function balanceOf(address who) external view returns (uint256) {
        uint256 b = _balance(who);
        return b;
    }

    function mine() external view returns (uint256) {
        return _balance(msg.sender);
    }

    function canSpend(address who, uint256 amount) external view returns (bool) {
        return _balance(who) >= amount;
    }

    function check(uint256 amount) external pure {
        if (amount == 0) revert NullAmount();
    }

    function _move(address from, address to, uint256 amount) internal {
        LedgerStorage storage $ = _ledger();
        uint256 have = $.balances[from];
        if (have < amount) revert Insufficient(have, amount);
        $.balances[from] = have - amount;
        $.balances[to] += amount;
        emit Moved(from, to, amount);
    }

    function send(address to, uint256 amount) external {
        _move(msg.sender, to, amount);
    }

    function mint(uint256 amount) external {
        LedgerStorage storage $ = _ledger();
        $.supply += amount;
        $.balances[msg.sender] += amount;
    }

    function setEpoch(uint64 e) external {
        _ledger().epoch = e;
    }
}
