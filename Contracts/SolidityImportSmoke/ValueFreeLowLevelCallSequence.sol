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

/// A call-checking library over an arbitrary `bytes` payload: a failed call bubbles its
/// complete revert data, a successful call accepts empty returndata or a `true` word, and
/// every other answer is rejected with the caller's own error.
library CallHelpers {
    error EmptyError();
    error ReturnedFalse();

    /// Bubble `errMsg` verbatim; a zero-length buffer is not a revert of its own.
    function revertBytes(bytes memory errMsg) internal pure {
        if (errMsg.length > 0) {
            assembly ("memory-safe") {
                revert(add(32, errMsg), mload(errMsg))
            }
        }
    }

    /// Empty returndata is accepted (a non-standard token or an account without code); a word
    /// is decoded only when the buffer holds at least one, so a short buffer is never read past
    /// its own bytes.
    function isEmptyOrTrueReturn(bytes memory data) internal pure returns (bool) {
        return data.length == 0 || (data.length >= 32 && abi.decode(data, (bool)));
    }

    /// The delegated failure policy: bubble a failed call's data (or reject an empty failure),
    /// and bubble the answer of a successful call that is neither empty nor `true`.
    function checkCall(bool ok, bytes memory data) internal pure {
        if (!ok) {
            revertBytes(data);
            revert EmptyError();
        }
        if (!isEmptyOrTrueReturn(data)) revertBytes(data);
    }

    /// The declaration inside an inlined void helper: the payload is a `bytes` parameter,
    /// not an `abi.encodeCall`, so it takes the general value-free path.
    function callAndCheck(address target, bytes calldata payload) internal {
        (bool ok, bytes memory data) = target.call(payload);
        checkCall(ok, data);
    }
}

contract ValueFreeLowLevelCallFixture {
    error StrictFalse();

    uint256 private calls;
    uint256 private writes;
    uint256 private remembered;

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

    /// The same declaration inside an inlined void helper, with the library's failure policy.
    function delegated(address target, bytes calldata payload) external {
        CallHelpers.callAndCheck(target, payload);
        writes += 1;
    }

    /// The two-statement sequence's shape with a strict optional-bool validation: the payload is
    /// the same `abi.encodeCall` and the failure is forwarded inline, so only the missing
    /// `returndata.length == 0` escape separates it from that sequence. An empty answer is
    /// therefore rejected here and accepted there.
    function strictBool(address target, address to, uint256 amount) external {
        (bool success, bytes memory data) =
            target.call(abi.encodeCall(ITarget.ping, (to, amount)));
        if (!success) {
            assembly ("memory-safe") {
                revert(add(data, 0x20), mload(data))
            }
        }
        require(abi.decode(data, (bool)), StrictFalse());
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

    /// The returndata length is written to storage after the call.
    function remember(address target, bytes calldata payload) external {
        (, bytes memory data) = target.call(payload);
        remembered = data.length;
    }

    /// `abi.encodeWithSelector` payload (not an `abi.encodeCall`), assembled in the root.
    function pingViaSelector(address target, address to, uint256 amount) external {
        (bool ok, bytes memory data) =
            target.call(abi.encodeWithSelector(ITarget.ping.selector, to, amount));
        if (!ok) CallHelpers.revertBytes(data);
        if (!CallHelpers.isEmptyOrTrueReturn(data)) revert CallHelpers.ReturnedFalse();
    }

    function stored() external view returns (uint256, uint256, uint256) {
        return (calls, writes, remembered);
    }
}
