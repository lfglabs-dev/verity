// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A value-free low-level call declaration that is NOT the two-statement
// Solady/OpenZeppelin optional-bool sequence: `(bool success, bytes memory data) =
// target.call(payload);` lowers as an ordinary declaration through the closed
// `YulMemoryCall.module false` transport, `success` is an ordinary `bool` local, and
// `data` is solc's `extract_returndata` buffer of the complete return or revert data.
// The caller decides what a failure means, so forwarding, an optional-bool check and
// any other read of either local are ordinary statements. The payload may be any
// admitted `bytes` value: an `abi.encodeCall`, an `abi.encodeWithSelector`, a memory or
// calldata `bytes`, a literal.

interface ITarget {
    function ping(address to, uint256 amount) external returns (bool);
}

/// A token-safety library in the shape of the delegated-withdrawal path: bubble a
/// failed call's complete returndata, then require an empty or `true` return word.
library CallHelpers {
    error ReturnedFalse();

    function revertBytes(bytes memory errMsg) internal pure {
        if (errMsg.length > 0) {
            assembly ("memory-safe") {
                revert(add(32, errMsg), mload(errMsg))
            }
        }
    }

    function isEmptyOrTrueReturn(bytes memory data) internal pure returns (bool) {
        return data.length == 0 || abi.decode(data, (bool));
    }

    function bubbleOrError(bool ok, bytes memory data) internal pure {
        if (!ok) revertBytes(data);
        if (!isEmptyOrTrueReturn(data)) revert ReturnedFalse();
    }

    /// The declaration inside an inlined void helper: the payload is a `bytes` parameter,
    /// not an `abi.encodeCall`, so it takes the general value-free path.
    function callAndCheck(address target, bytes calldata payload) internal {
        (bool ok, bytes memory data) = target.call(payload);
        bubbleOrError(ok, data);
    }
}

contract ValueFreeLowLevelCallFixture {
    uint256 private calls;
    uint256 private writes;
    mapping(address => uint256) private tally;

    event Forwarded(address indexed target, bool ok, uint256 size);

    /// Root form: bubble a failure, reject a `false` return word, then write state and log
    /// after the call (the call is a reentrancy window).
    function forward(address target, bytes calldata payload) external returns (bool ok) {
        (bool success, bytes memory data) = target.call(payload);
        if (!success) CallHelpers.revertBytes(data);
        if (!CallHelpers.isEmptyOrTrueReturn(data)) revert CallHelpers.ReturnedFalse();
        calls += 1;
        emit Forwarded(target, success, data.length);
        return success;
    }

    /// The same declaration inside an inlined void helper, followed by state writes.
    function delegated(address target, bytes calldata payload) external {
        CallHelpers.callAndCheck(target, payload);
        writes += 1;
        tally[target] += 1;
    }

    /// Only the success bit is bound; nothing reverts by itself.
    function fire(address target, bytes calldata payload) external returns (bool) {
        (bool success, ) = target.call(payload);
        return success;
    }

    /// Only the returndata is bound, and only its length is read.
    function probe(address target, bytes calldata payload) external returns (uint256) {
        (, bytes memory data) = target.call(payload);
        return data.length;
    }

    /// Returndata length written to storage after the call.
    function remember(address target, bytes calldata payload) external {
        (, bytes memory data) = target.call(payload);
        tally[target] = data.length;
    }

    /// `abi.encodeWithSelector` payload (not an `abi.encodeCall`), assembled in the root.
    function pingViaSelector(address target, address to, uint256 amount) external {
        (bool ok, bytes memory data) =
            target.call(abi.encodeWithSelector(ITarget.ping.selector, to, amount));
        if (!ok) CallHelpers.revertBytes(data);
        if (!CallHelpers.isEmptyOrTrueReturn(data)) revert CallHelpers.ReturnedFalse();
    }

    function stored(address account) external view returns (uint256, uint256, uint256) {
        return (calls, writes, tally[account]);
    }
}
