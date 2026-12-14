// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// What a call that carries value does, and what a call that carries none of the contract's
// selectors does. `msg.value` is credited to the contract's balance before its code runs, so a
// payable function reads its own payment in `address(this).balance`, and a revert gives it back;
// a function that is not payable reverts on a nonzero value before anything else; `receive` runs
// on empty calldata, `fallback` on any other calldata that selects no function, and a contract
// without the entry point that applies reverts with empty data. Four contracts hold the four
// combinations of the two default entry points; every one has the same functions otherwise.
// The counters are written by every entry point, so the state tells which one ran.

abstract contract PayableDispatchBase {
    uint256 internal total;
    uint256 internal count;

    event Accepted(address indexed from, uint256 amount);

    function deposit() external payable {
        total += msg.value;
        count += 1;
        emit Accepted(msg.sender, msg.value);
    }

    // Credits `msg.value` first and reverts after, when it exceeds `limit`.
    function depositUpTo(uint256 limit) external payable {
        total += msg.value;
        if (msg.value > limit) {
            revert();
        }
        count += 1;
    }

    // The payment and the balance as the function itself sees them.
    function peek() external payable returns (uint256, uint256) {
        return (msg.value, address(this).balance);
    }

    // Not payable: a nonzero value reverts before the body runs.
    function increment(uint256 by) external {
        count += by;
    }

    // A `view` function is not payable either.
    function read() external view returns (uint256, uint256, uint256) {
        return (total, count, address(this).balance);
    }
}

// No `receive`, no `fallback`: every call that selects no function reverts with empty data.
contract PayableDispatchNone is PayableDispatchBase {}

// `fallback` only, payable: it runs on empty calldata too, whatever the value.
contract PayableDispatchFallback is PayableDispatchBase {
    fallback() external payable {
        total += msg.value;
        count += 10000;
        emit Accepted(msg.sender, msg.value);
    }
}

// `receive` only: empty calldata runs it, any other unmatched calldata reverts.
contract PayableDispatchReceive is PayableDispatchBase {
    receive() external payable {
        total += msg.value;
        count += 100;
        emit Accepted(msg.sender, msg.value);
    }
}

// Both: empty calldata runs `receive`, other unmatched calldata runs `fallback`, which is not
// payable here, so a value sent with it reverts.
contract PayableDispatchBoth is PayableDispatchBase {
    receive() external payable {
        total += msg.value;
        count += 100;
        emit Accepted(msg.sender, msg.value);
    }

    fallback() external {
        count += 10000;
    }
}
