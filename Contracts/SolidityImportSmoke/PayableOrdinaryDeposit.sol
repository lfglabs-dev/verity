// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A stateful contract with a payable ordinary entrypoint. The importer models ordinary roots as
/// nonpayable, so a whole-contract import of this contract must withhold certification: a raw
/// transaction could otherwise reach `deposit()` with value attached while the model rejects it.
contract PayableOrdinaryDeposit {
    uint256 private counter;

    function deposit() external payable {
        counter += msg.value;
    }

    function counterValue() external view returns (uint256) {
        return counter;
    }
}
