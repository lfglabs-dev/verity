// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// State-changing typed interface calls in a contract without state variables (#2842): one
// `uint256` word (logged and returned, and with a `bytes` argument), one `bool` word with an
// `address` argument and a `(uint256, address)` tuple. A re-entering callee calls `ping` back, whose log must precede the
// caller's post-call log.
// `check_nonview_typed_call.py --case stateless` runs it A/B/C against `ReentrantCallbackHook`.

interface IStatelessTarget {
    function next() external returns (uint256);
    function flag(address account) external returns (bool);
    function pair() external returns (uint256, address);
    function nextFor(bytes calldata data) external returns (uint256);
}

contract NonviewTypedCallStatelessSequence {
    error Refused(uint256 code);
    event Pinged();
    event Seen(uint256 value);
    event Flagged(bool value);

    function ping() external {
        emit Pinged();
    }

    function refuse() external pure {
        revert Refused(9);
    }

    function statelessWord(address target) external {
        uint256 value = IStatelessTarget(target).next();
        emit Seen(value);
    }

    function statelessReturn(address target) external returns (uint256) {
        return IStatelessTarget(target).next();
    }

    function statelessFlag(address target) external {
        bool value = IStatelessTarget(target).flag(target);
        emit Flagged(value);
    }

    function statelessBytes(address target, bytes calldata data) external {
        uint256 value = IStatelessTarget(target).nextFor(data);
        emit Seen(value);
    }

    function statelessPair(address target) external {
        (uint256 first, address second) = IStatelessTarget(target).pair();
        emit Seen(first + uint160(second));
    }
}
