// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Typed external calls whose result is `(bool, bytes memory)`, destructured into locals: a
// payable relay called with `{value: v}` and named arguments (in declared order and
// reordered), positionally, without a value and with either component elided; a `view` and a
// state-changing function of an interface that hands back arbitrary, possibly malformed,
// return data. The shape `executeAction` lends roles to a target around the relayed call
// (typed calls in loops over a `uint64[] calldata`), verifies the outcome with
// `verifyCallResult` (bubbling the relayed revert data, `FailedCall()` when there is none),
// emits it with the calldata and the roles, and returns it. `payReordered` pins the order of
// out-of-order named arguments of a typed value call without return values.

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

interface IRoleBook {
    function grantRole(uint64 roleId_, address account_) external;
    function revokeRole(uint64 roleId_, address account_) external;
}

interface IRawPair {
    function rawPair(bytes calldata blob) external returns (bool ok, bytes memory data);
    function rawPairView(bytes calldata blob) external view returns (bool ok, bytes memory data);
}

interface IPayee {
    function pay(uint256 a, uint256 b) external payable;
}

/// Records the roles lent to each account; refuses a role from 1000 on with data.
contract RoleBook {
    mapping(uint64 => mapping(address => uint256)) private held;
    uint256 private trail;

    error RoleRefused(uint64 role);

    function grantRole(uint64 roleId_, address account_) external {
        if (roleId_ >= 1000) revert RoleRefused(roleId_);
        held[roleId_][account_] += 1;
        unchecked {
            trail = trail * 31 + roleId_ + 1;
        }
    }

    function revokeRole(uint64 roleId_, address account_) external {
        held[roleId_][account_] -= 1;
        unchecked {
            trail = trail * 37 + roleId_ + 7;
        }
    }
}

/// Calls `target_` with `callData_` and the value sent along, and returns the outcome.
contract CallRelay {
    function relay(address target_, bytes calldata callData_)
        external
        payable
        returns (bool success, bytes memory returnData)
    {
        (success, returnData) = target_.call{value: msg.value}(callData_);
    }
}

/// The target of an action. The byte after the selector picks the outcome: echo the calldata
/// (0 and any other value), revert with `Refused(value, calldata)` (1), revert with empty data
/// (2), return nothing (3), return (4) or revert with (5) the rest of the calldata verbatim.
contract ActionTarget {
    uint256 private received;
    uint256 private calls;

    event Got(address indexed from, uint256 value, bytes data);

    error Refused(uint256 value, bytes data);

    fallback(bytes calldata data) external payable returns (bytes memory) {
        uint8 mode = data.length > 4 ? uint8(data[4]) : 0;
        if (mode == 1) revert Refused(msg.value, data);
        if (mode == 2) revert();
        if (mode == 5) {
            bytes memory raw = data[5:];
            assembly {
                revert(add(raw, 0x20), mload(raw))
            }
        }
        received += msg.value;
        calls += 1;
        emit Got(msg.sender, msg.value, data);
        if (mode == 3) return "";
        if (mode == 4) {
            bytes memory raw = data[5:];
            assembly {
                return(add(raw, 0x20), mload(raw))
            }
        }
        return data;
    }
}

/// `rawPair(blob)` / `rawPairView(blob)` return `blob` verbatim as return data (not
/// ABI-encoded), or revert with the rest of it when its first byte is `0xff`.
contract RawPairResponder {
    fallback(bytes calldata data) external payable returns (bytes memory) {
        bytes memory blob = abi.decode(data[4:], (bytes));
        if (blob.length > 0 && blob[0] == 0xff) {
            assembly {
                revert(add(blob, 0x21), sub(mload(blob), 1))
            }
        }
        assembly {
            return(add(blob, 0x20), mload(blob))
        }
    }
}

contract BoolBytesCallFixture {
    address private relayHop;
    IRoleBook private roleBook;
    uint256 private executed;

    event ActionExecuted(address target, uint256 value, bytes callData, uint64[] roles, bytes resultData);
    event PairSeen(bool ok, bytes data);

    error TargetZeroAddress();
    error TargetIsSelf();
    error CallDataMissingSelector(uint256 length);
    error PairFailed();

    function setup(address relay_, address roles_) external {
        relayHop = relay_;
        roleBook = IRoleBook(roles_);
    }

    function fund() external payable {}

    function executeAction(address target_, uint256 value_, bytes calldata callData_, uint64[] calldata roles_)
        external
        payable
        returns (bytes memory)
    {
        require(target_ != address(0), TargetZeroAddress());
        require(target_ != address(this), TargetIsSelf());
        require(callData_.length >= 4, CallDataMissingSelector(callData_.length));
        executed += 1;

        for (uint256 i = 0; i < roles_.length; ++i) {
            roleBook.grantRole({roleId_: roles_[i], account_: target_});
        }

        (bool success, bytes memory returnData) =
            CallRelay(relayHop).relay{value: value_}({target_: target_, callData_: callData_});

        for (uint256 i = 0; i < roles_.length; ++i) {
            roleBook.revokeRole({roleId_: roles_[i], account_: target_});
        }

        bytes memory resultData = CallResultLib.verifyCallResult({success: success, returndata: returnData});

        emit ActionExecuted({target: target_, value: value_, callData: callData_, roles: roles_, resultData: resultData});

        return resultData;
    }

    function relayPositional(address target_, uint256 value_, bytes calldata callData_)
        external
        payable
        returns (bytes memory)
    {
        (bool ok, bytes memory data) = CallRelay(relayHop).relay{value: value_}(target_, callData_);
        emit PairSeen(ok, data);
        return data;
    }

    function relayReordered(address target_, uint256 value_, bytes calldata callData_)
        external
        returns (bytes memory)
    {
        (bool ok, bytes memory data) =
            CallRelay(relayHop).relay{value: value_}({callData_: callData_, target_: target_});
        emit PairSeen(ok, data);
        return data;
    }

    function relayDataOnly(address target_, bytes calldata callData_) external returns (bytes memory) {
        (, bytes memory data) = CallRelay(relayHop).relay(target_, callData_);
        return data;
    }

    function relayFlagOnly(address target_, uint256 value_, bytes calldata callData_) external returns (bool) {
        (bool ok,) = CallRelay(relayHop).relay{value: value_}(target_, callData_);
        return ok;
    }

    function relayTwice(address first_, address second_, bytes calldata callData_)
        external
        returns (bytes memory)
    {
        (bool ok, bytes memory one) = CallRelay(relayHop).relay(first_, callData_);
        (bool ok2, bytes memory two) = CallRelay(relayHop).relay{value: 1}(second_, one);
        emit PairSeen(ok && ok2, two);
        bytes memory both = bytes.concat(one, two);
        return both;
    }

    function rawPair(address responder, bytes calldata blob) external returns (bytes memory) {
        (bool ok, bytes memory data) = IRawPair(responder).rawPair(blob);
        emit PairSeen(ok, data);
        return data;
    }

    function rawPairView(address responder, bytes calldata blob) external view returns (bytes memory) {
        (bool ok, bytes memory data) = IRawPair(responder).rawPairView(blob);
        require(ok, PairFailed());
        return data;
    }

    function payReordered(address payee, uint256 x, uint256 y) external {
        IPayee(payee).pay{value: 3}({b: x, a: y});
    }
}

contract BoolBytesCallUnsupported {
    address private relayHop;
    uint256 private counter;

    function gasOption(address target_, bytes calldata callData_) external returns (bytes memory) {
        (bool ok, bytes memory data) = CallRelay(relayHop).relay{value: 1, gas: 50000}(target_, callData_);
        ok;
        return data;
    }

    function statefulValue(address target_, bytes calldata callData_) external returns (bytes memory) {
        (bool ok, bytes memory data) = CallRelay(relayHop).relay{value: _bump()}(target_, callData_);
        ok;
        return data;
    }

    function reassigned(address target_, bytes calldata callData_) external returns (bytes memory) {
        (bool ok, bytes memory data) = CallRelay(relayHop).relay(target_, callData_);
        ok;
        data = "";
        return data;
    }

    function existingLocals(address target_, bytes calldata callData_) external returns (bytes memory data) {
        bool ok;
        (ok, data) = CallRelay(relayHop).relay(target_, callData_);
    }

    function effectfulReorder(address payee, uint256 x) external {
        IPayee(payee).pay{value: 3}({b: _bump(), a: x});
    }

    function _bump() internal returns (uint256) {
        counter += 1;
        return counter;
    }
}
