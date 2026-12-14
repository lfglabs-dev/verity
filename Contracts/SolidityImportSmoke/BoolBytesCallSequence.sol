// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Typed external calls whose result is `(bool, bytes memory)`, destructured into locals.
//
// - `relayPositional` / `relayReordered`: a payable relay called with `{value: v}`, positional
//   and with the named arguments out of order (solc encodes them in parameter order).
// - `relayDataOnly` / `relayFlagOnly`: either component elided; both are still decoded.
// - `relayView`: the same shape for a `view` function (a `staticcall`).
// - `relayTwice`: a second call whose argument is the first call's `bytes` result.
// - `dispatch`: the relay of a call between typed void calls in two loops over a
//   `uint64[] calldata`, named arguments throughout, the outcome verified with
//   `verifyCallResult` (bubbling the relayed revert data, `FailedCall()` when there is none),
//   emitted with its inputs and returned.
//
// The callees are the recording reply responders (`RecordingReplyResponder`), each answering
// every call with one configured raw reply: well-formed `(bool, bytes)` data of several sizes
// and heads, and malformed data (a dirty bool, short return data, offsets and lengths at and
// past `2^64 - 1`, a length past the end), or reverting with it. Plus an account without code.

/// `Address.verifyCallResult` and `LowLevelCall.bubbleRevert` of OpenZeppelin Contracts v5,
/// restated under neutral names.
library CallResultLib {
    error FailedCall();

    function verifyCallResult(bool success, bytes memory returndata) internal pure returns (bytes memory) {
        if (success) {
            return returndata;
        } else if (returndata.length > 0) {
            bubbleRevert(returndata);
        } else {
            revert FailedCall();
        }
    }

    function bubbleRevert(bytes memory returndata) internal pure {
        assembly ("memory-safe") {
            revert(add(returndata, 0x20), mload(returndata))
        }
    }
}

interface ILedger {
    function grant(uint64 id, address account) external;
    function revoke(uint64 id, address account) external;
}

interface IRelay {
    function relay(address target, bytes calldata callData)
        external
        payable
        returns (bool success, bytes memory returnData);

    function relayView(address target, bytes calldata callData)
        external
        view
        returns (bool success, bytes memory returnData);
}

interface IWordRelay {
    function relayWord(address target, bytes calldata callData)
        external
        returns (uint256 word, bytes memory returnData);
}

contract BoolBytesCallFixture {
    address private hop;
    ILedger private ledger;
    uint256 private executed;

    event Dispatched(address target, uint256 value, bytes callData, uint64[] ids, bytes resultData);
    event PairSeen(bool ok, bytes data);

    error ZeroTarget();
    error TargetIsSelf();
    error ShortCallData(uint256 length);
    error PairFailed();

    function setup(address hop_, address ledger_) external {
        hop = hop_;
        ledger = ILedger(ledger_);
    }

    function dispatch(address target, uint256 value, bytes calldata callData, uint64[] calldata ids)
        external
        returns (bytes memory)
    {
        require(target != address(0), ZeroTarget());
        require(target != address(this), TargetIsSelf());
        require(callData.length >= 4, ShortCallData(callData.length));
        executed += 1;

        for (uint256 i = 0; i < ids.length; ++i) {
            ledger.grant({id: ids[i], account: target});
        }

        (bool success, bytes memory returnData) =
            IRelay(hop).relay{value: value}({target: target, callData: callData});

        for (uint256 i = 0; i < ids.length; ++i) {
            ledger.revoke({id: ids[i], account: target});
        }

        bytes memory resultData = CallResultLib.verifyCallResult({success: success, returndata: returnData});

        emit Dispatched({target: target, value: value, callData: callData, ids: ids, resultData: resultData});

        return resultData;
    }

    function relayPositional(address relay, address target, uint256 value, bytes calldata callData)
        external
        returns (bytes memory)
    {
        (bool ok, bytes memory data) = IRelay(relay).relay{value: value}(target, callData);
        emit PairSeen(ok, data);
        return data;
    }

    function relayReordered(address relay, address target, uint256 value, bytes calldata callData)
        external
        returns (bytes memory)
    {
        (bool ok, bytes memory data) = IRelay(relay).relay{value: value}({callData: callData, target: target});
        emit PairSeen(ok, data);
        return data;
    }

    function relayDataOnly(address relay, address target, bytes calldata callData)
        external
        returns (bytes memory)
    {
        (, bytes memory data) = IRelay(relay).relay(target, callData);
        return data;
    }

    function relayFlagOnly(address relay, address target, uint256 value, bytes calldata callData)
        external
        returns (bool)
    {
        (bool ok,) = IRelay(relay).relay{value: value}(target, callData);
        return ok;
    }

    function relayTwice(address first, address second, bytes calldata callData)
        external
        returns (bytes memory)
    {
        (bool ok, bytes memory one) = IRelay(first).relay(second, callData);
        (bool ok2, bytes memory two) = IRelay(second).relay{value: 1}(first, one);
        emit PairSeen(ok && ok2, two);
        bytes memory both = bytes.concat(one, two);
        return both;
    }

    function relayView(address relay, address target, bytes calldata callData)
        external
        view
        returns (bytes memory)
    {
        (bool ok, bytes memory data) = IRelay(relay).relayView(target, callData);
        require(ok, PairFailed());
        return data;
    }
}

// The nearest unsupported shapes, each rejected with a located message.
contract BoolBytesCallUnsupported {
    uint256 private counter;

    function _bump() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    function gasOption(address relay, address target, bytes calldata callData) external returns (bytes memory) {
        (bool ok, bytes memory data) = IRelay(relay).relay{value: 1, gas: 50000}(target, callData);
        ok;
        return data;
    }

    function statefulValue(address relay, address target, bytes calldata callData)
        external
        returns (bytes memory)
    {
        (bool ok, bytes memory data) = IRelay(relay).relay{value: _bump()}(target, callData);
        ok;
        return data;
    }

    function reassigned(address relay, address target, bytes calldata callData) external returns (bytes memory) {
        (bool ok, bytes memory data) = IRelay(relay).relay(target, callData);
        ok;
        data = "";
        return data;
    }

    function existingLocals(address relay, address target, bytes calldata callData)
        external
        returns (bytes memory data)
    {
        bool ok;
        (ok, data) = IRelay(relay).relay(target, callData);
    }

    function wordFirst(address relay, address target, bytes calldata callData) external returns (bytes memory) {
        (uint256 word, bytes memory data) = IWordRelay(relay).relayWord(target, callData);
        word;
        return data;
    }

    function effectfulOperand(address relay, bytes calldata callData) external returns (bytes memory) {
        (bool ok, bytes memory data) = IRelay(relay).relay(address(uint160(_bump())), callData);
        ok;
        return data;
    }

    // Two operands that may fail: swapping them could change which failure comes first, so the
    // named arguments are not put in declared order, and encoding them as written would be wrong.
    function namedUnordered(address relay, uint256 x, bytes calldata callData)
        external
        returns (bytes memory)
    {
        (bool ok, bytes memory data) =
            IRelay(relay).relay({callData: callData, target: address(uint160(x + 1))});
        ok;
        return data;
    }
}
