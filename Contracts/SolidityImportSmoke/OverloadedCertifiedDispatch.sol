// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @notice Minimal overloaded contract for `CertifiedDispatch` regression checks.
/// The two `deposit` overloads share one bare name, carry distinct selectors, and have
/// different payability (`nonpayable` vs `payable`).
contract OverloadedCertifiedDispatch {
    uint256 public total;

    function deposit(uint256 amount) external returns (uint256) {
        total += amount;
        return total;
    }

    function deposit(uint256 amount, uint256 bonus) external payable returns (uint256) {
        total += amount + bonus + msg.value;
        return total;
    }
}
