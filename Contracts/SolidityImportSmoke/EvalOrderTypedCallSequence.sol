// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Evaluation order of sibling expressions beside a state-changing typed interface call (#3265):
// internal-call arguments and multi-value `return` components (directly, through an inlined
// helper, and in a helper loop), a `type(T).max` argument, and indexed reads among `abi.encode`
// arguments. Every position evaluates left to right on solc 0.8.24, 0.8.28, 0.8.34 and 0.8.38,
// legacy and via-IR: a `total` sibling on the call's left is read before the call (and before
// the callee's re-entrant `poke`), one on its right after it, and a revert stops the later
// siblings. `check_eval_order_typed_call.py` runs it A/B/C against `ReentrantCallbackHook`
// accounts.

interface IEvalOrderTarget {
    function next() external returns (uint256);
    function take(uint256 amount) external returns (uint256);
}

contract EvalOrderTypedCallSequence {
    error Refused(uint256 code);
    error Halted(uint256 seen);

    uint256 public total;
    uint256 public seen;
    uint256 public trace;
    mapping(uint256 => uint256) public entries;

    function poke(uint256 value) external {
        total = value;
    }

    function refuse() external pure {
        revert Refused(9);
    }

    function _next(address target) internal returns (uint256) {
        return IEvalOrderTarget(target).next();
    }

    function _bump() internal returns (uint256) {
        total += 1;
        trace = trace * 10 + 1;
        return total;
    }

    function _guard(bool halt) internal returns (uint256) {
        trace = trace * 10 + 2;
        if (halt) {
            revert Halted(total);
        }
        return total;
    }

    function _record(uint256 a, uint256 b) internal {
        seen = a * 1000 + b;
    }

    function _record3(uint256 a, uint256 b, uint256 c) internal {
        seen = (a * 1000 + b) * 1000 + c;
    }

    function _readThenCall(address target) internal returns (uint256, uint256) {
        return (total, IEvalOrderTarget(target).next());
    }

    function _callThenRead(address target) internal returns (uint256, uint256) {
        return (_next(target), total);
    }

    function _loopReturn(address target, uint256 rounds) internal returns (uint256, uint256) {
        for (uint256 i = 0; i < rounds; i++) {
            if (i == 1) {
                return (total, IEvalOrderTarget(target).next());
            }
        }
        return (0, 0);
    }

    // B03: internal-call arguments.
    function argsReadThenCall(address target) external {
        _record(total, IEvalOrderTarget(target).next());
    }

    function argsCallThenRead(address target) external {
        _record(_next(target), total);
    }

    function argsSenderThenHelper(address target) external {
        _record(uint256(uint160(msg.sender)) % 1000, _next(target));
    }

    function argsBumpThenCall(address target) external {
        _record3(_bump(), _next(target), total);
    }

    function argsCallThenBump(address target) external {
        _record3(_next(target), _bump(), total);
    }

    function argsCallThenGuard(address target, bool halt) external {
        _record(_next(target), _guard(halt));
    }

    function argsGuardThenCall(address target, bool halt) external {
        _record(_guard(halt), _next(target));
    }

    // B04: multi-value return components.
    function tupleReadThenCall(address target) external {
        (uint256 a, uint256 b) = _readThenCall(target);
        seen = a * 1000 + b;
    }

    function tupleCallThenRead(address target) external {
        (uint256 a, uint256 b) = _callThenRead(target);
        seen = a * 1000 + b;
    }

    function tupleLoop(address target) external {
        (uint256 a, uint256 b) = _loopReturn(target, 2);
        seen = a * 1000 + b;
    }

    function tupleDeclaration(address target) external {
        (uint256 a, uint256 b) = (total, IEvalOrderTarget(target).next());
        seen = a * 1000 + b;
    }

    // B32: a `type(T).max` argument of a typed external call.
    function takeMax(address target) external {
        seen = IEvalOrderTarget(target).take(type(uint256).max);
    }

    // B48: indexed reads among `abi.encode` arguments, read and bounds-checked in place.
    function encodedIndex(uint256[] calldata values, uint256 index, uint256 extra)
        external
        returns (bytes32)
    {
        bytes32 digest = keccak256(abi.encode(values[index], extra + 1, entries[total]));
        seen = uint256(digest) % 1000;
        return digest;
    }

    function setEntry(uint256 key, uint256 value) external {
        entries[key] = value;
    }
}
