// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Payable roots and `receive()`. solc compiles a `payable` external function without the
// callvalue check every other external function starts with, credits the call's value to the
// contract's balance before its code runs (so a payable root reads its own payment in
// `address(this).balance`), and dispatches empty calldata to `receive()` (payable by definition);
// any other calldata that selects no function reverts with empty data, as there is no `fallback`.
// The fixture has payable roots that read `msg.value` (a value check, storage, an event, return
// values), an empty payable root, a payable relay that forwards `msg.value` with a low-level call,
// nonpayable and view roots (one of them reads the contract's balance), and a `receive()` that
// admits only a configured sender (any sender while none is set) and records the value. The relay
// target is any account: a contract that accepts, one that refuses, or an account without code.

contract PayableRootFixture {
    event Deposited(address indexed from, address indexed to, uint256 amount, uint256 total);
    event Received(address indexed from, uint256 amount, uint256 total);
    event Poked(address indexed from, uint256 count);

    error ZeroAmount();
    error OnlyGate(address sender);

    address private gate;
    uint256 private total;
    uint256 private pokes;
    mapping(address => uint256) private credit;

    function _msgSender() internal view returns (address) {
        return msg.sender;
    }

    // Payable roots.
    function deposit(address to) external payable returns (uint256) {
        require(msg.value != 0, ZeroAmount());
        total += msg.value;
        credit[to] += msg.value;
        emit Deposited(msg.sender, to, msg.value, total);
        return total;
    }

    function tip() external payable {}

    // The payment, and the balance as the root itself sees it: the payment is already in it.
    function paid() external payable returns (uint256, uint256) {
        return (msg.value, address(this).balance);
    }

    function relay(address target, bytes calldata data)
        external
        payable
        returns (bool success, bytes memory returnData)
    {
        (success, returnData) = target.call{value: msg.value}(data);
    }

    // Nonpayable roots.
    function setGate(address gate_) external {
        gate = gate_;
    }

    function poke() external returns (uint256) {
        pokes += 1;
        emit Poked(msg.sender, pokes);
        return pokes;
    }

    // View roots: not payable either.
    function creditOf(address who) external view returns (uint256) {
        return credit[who];
    }

    function totalReceived() external view returns (uint256) {
        return total;
    }

    function held() external view returns (uint256) {
        return address(this).balance;
    }

    receive() external payable {
        address sender = _msgSender();
        require(gate == address(0) || sender == gate, OnlyGate(sender));
        total += msg.value;
        emit Received(sender, msg.value, total);
    }
}

// A contract without `receive()`: importing `function receive()` names no function.
contract PayableRootNoReceive {
    uint256 private count;

    function bump() external payable {
        count += msg.value;
    }
}

// A contract with a `fallback`: no root selects it (its name is empty and it has no selector), so
// importing `function fallback()` names no function either; the payable root beside it is
// imported payable.
contract PayableRootWithFallback {
    uint256 private count;

    function bump() external payable {
        count += msg.value;
    }

    fallback() external payable {
        count += 1;
    }
}

// A payable root of a contract with no state variables: it compiles payable like any other.
contract PayableRootStateless {
    function accept() external payable {}

    function echo() external payable returns (uint256) {
        return msg.value;
    }
}
