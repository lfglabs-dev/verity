// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Typed external calls whose single `bytes memory` result is discarded, in the shape
// of an EVC collateral control: a `payable` or `nonpayable` interface call, scalar
// arguments and one `abi.encodeCall` bytes payload, as a whole expression statement.
// The callee is expected to return ABI-encoded `bytes`; the caller validates and
// decodes that result before discarding it, as solc does, and only then continues.
interface ILeafAction {
    function forward(address to, uint256 amount) external returns (bool);
    function ping() external returns (bool);
}

interface IDiscardedBytesTarget {
    function touch() external;
    function notify(address to, address from, uint256 amount, bytes calldata payload)
        external payable returns (bytes memory);
    function notifyNonpayable(address to, address from, uint256 amount, bytes calldata payload)
        external returns (bytes memory);
}

contract DiscardedBytesCallFixture {
    uint256 private count;
    uint256 private lastAmount;
    mapping(address => uint256) private receipts;

    function runPayable(address target, address to, address from, uint256 amount) external {
        count += 1;
        lastAmount = amount;
        IDiscardedBytesTarget(target).notify(
            to, from, amount, abi.encodeCall(ILeafAction.forward, (to, amount)));
        receipts[target] += amount + 1;
    }

    function runNonpayable(address target, address to, address from, uint256 amount) external {
        count += 1;
        lastAmount = amount;
        IDiscardedBytesTarget(target).notifyNonpayable(
            to, from, amount, abi.encodeCall(ILeafAction.forward, (to, amount)));
        receipts[target] += amount + 2;
    }

    function runShortPayload(address target, address to) external {
        count += 1;
        IDiscardedBytesTarget(target).notify(
            to, to, 0, abi.encodeCall(ILeafAction.ping, ()));
    }

    function runAfterVoidCall(address voidTarget, address target, address to) external {
        count += 1;
        IDiscardedBytesTarget(voidTarget).touch();
        IDiscardedBytesTarget(target).notify(
            to, to, 0, abi.encodeCall(ILeafAction.ping, ()));
    }
}
