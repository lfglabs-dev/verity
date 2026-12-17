// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A stateful contract with a payable ordinary entrypoint (`deposit`) beside a view one
/// (`counterValue`). Whole-contract import certifies `deposit()` as payable and `counterValue()` as
/// nonpayable, matching solc's ABI.
contract PayableOrdinaryDeposit {
    uint256 private counter;

    function deposit() external payable {
        counter += msg.value;
    }

    function counterValue() external view returns (uint256) {
        return counter;
    }
}
