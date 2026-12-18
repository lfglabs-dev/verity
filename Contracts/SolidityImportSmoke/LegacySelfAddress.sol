// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

/// Read-only uses of the contract-to-address conversion `address(this)` under solc 0.7.6:
/// returned, compared with an argument and with the caller, widened to a word, and passed
/// through a private helper. `onlySelf` reverts for every external caller.
contract LegacySelfAddress {
    function self() external view returns (address) {
        return address(this);
    }

    function isSelf(address account) external view returns (bool) {
        return account == address(this);
    }

    function selfWord(uint256 mask) external view returns (uint256) {
        return word(address(this)) ^ mask;
    }

    function onlySelf(uint256 x) external view returns (uint256) {
        require(msg.sender == address(this), "self");
        return x;
    }

    function word(address account) private pure returns (uint256) {
        return uint256(account);
    }
}

interface LegacySelfAddressIface {}
contract LegacySelfAddressOther {}

/// Negative controls: non-`this` contract conversions and `.balance` reads remain rejected.
contract LegacySelfAddressRejected {
    function otherContract(LegacySelfAddressOther other) external pure returns (address) {
        return address(other);
    }

    function otherInterface(LegacySelfAddressIface other) external pure returns (address) {
        return address(other);
    }

    function toContract(address account) external pure returns (LegacySelfAddressOther) {
        return LegacySelfAddressOther(account);
    }

    function parenthesized() external view returns (address) {
        return address((this));
    }

    function selfBalance() external view returns (uint256) {
        return address(this).balance;
    }
}
