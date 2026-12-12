// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Payable roots and `receive()`. solc compiles a `payable` external function without the
// callvalue check every other external function starts with, and dispatches empty calldata
// to `receive()` (payable by definition); any other calldata without a matching selector
// reverts with empty data, as there is no `fallback`. The fixture has payable roots that
// read `msg.value` (a value check, storage, an event, a return value), an empty payable root,
// a payable relay that forwards `msg.value` with a low-level call, nonpayable and view roots,
// and a `receive()` that admits only a configured sender (any sender while none is set) and
// records the value. The relay target is a real contract that accepts and echoes, or refuses
// with a custom error.

contract PayableRootTarget {
    uint256 private mode;
    uint256 private received;

    event Got(address indexed from, uint256 value, bytes data);

    error Refused(uint256 value);

    constructor(uint256 mode_) {
        mode = mode_;
    }

    fallback(bytes calldata data) external payable returns (bytes memory) {
        if (mode == 1) revert Refused(msg.value);
        received += msg.value;
        emit Got(msg.sender, msg.value, data);
        return data;
    }
}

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

    function creditOf(address who) external view returns (uint256) {
        return credit[who];
    }

    function totalReceived() external view returns (uint256) {
        return total;
    }

    receive() external payable {
        address sender = _msgSender();
        require(gate == address(0) || sender == gate, OnlyGate({sender: sender}));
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
