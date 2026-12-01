// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.9.0;

/// Stateful internal helper calls in arithmetic binary operations and multi-argument
/// helper calls (#3050). Includes the issue's `CounterMathExample` contract (`scaleDown`
/// and `scaleUp`) alongside explicit evaluation-order, overflow/div-by-zero vs custom-revert,
/// mutable-storage read vs helper-mutation, multi-argument helper, and short-circuit probes.
contract CounterMathExample {
    error StepHalted(uint256 seen);
    error ZeroDivisor();
    error LeftStepFailed();
    error RightStepFailed();

    uint256 internal constant FACTOR = 10_000;
    uint256 public index = FACTOR;
    uint256 public lastUpdated;
    uint256 public trace;
    int256 public signedOffset;

    function configure(uint256 nextIndex, uint256 nextLastUpdated, int256 nextSigned) external {
        index = nextIndex;
        lastUpdated = nextLastUpdated;
        trace = 0;
        signedOffset = nextSigned;
    }

    function stepCounter() public returns (uint256) {
        if (block.timestamp > lastUpdated) {
            index += block.timestamp - lastUpdated;
            lastUpdated = block.timestamp;
        }
        trace = trace * 10 + 1;
        return index;
    }

    function _guardedStep(bool halt, uint256 delta) internal returns (uint256) {
        if (halt) {
            revert StepHalted(index);
        }
        index += delta;
        trace = trace * 10 + 2;
        return index;
    }

    function _stepAlpha(bool fail) internal returns (uint256) {
        if (fail) {
            revert LeftStepFailed();
        }
        index += 100;
        trace = trace * 10 + 3;
        return index;
    }

    function _stepBeta(bool fail) internal returns (uint256) {
        if (fail) {
            revert RightStepFailed();
        }
        index += 10;
        trace = trace * 10 + 4;
        return index;
    }

    function _stepFlag(bool fail, bool out) internal returns (bool) {
        if (fail) {
            revert RightStepFailed();
        }
        index += 7;
        trace = trace * 10 + 5;
        return out;
    }

    function _ceilDiv(uint256 x, uint256 y) internal pure returns (uint256 z) {
        unchecked {
            z = x != 0 ? ((x - 1) / y) + 1 : 0;
        }
    }

    function _denomCheck(uint256 d) internal pure returns (uint256) {
        if (d == 0) {
            revert ZeroDivisor();
        }
        return d;
    }

    function _combinePair(uint256 x, uint256 y) internal pure returns (uint256) {
        return x * 1_000_000 + y;
    }

    function _splitPair(uint256 x, uint256 y) internal pure returns (uint256, uint256) {
        return (x + 1, y + 2);
    }

    function _recordPair(uint256 x, uint256 y) internal {
        lastUpdated = x * 1_000 + y;
    }

    // 1. Issue #3050: stateful helper as right operand of `/` with checked `a * FACTOR` on left.
    function scaleDown(uint256 a) external returns (uint256) {
        return (a * FACTOR) / stepCounter();
    }

    // 2. Issue #3050: stateful helper inside `*` passed to multi-argument pure helper `_ceilDiv`.
    function scaleUp(uint256 b) external returns (uint256) {
        return _ceilDiv(b * stepCounter(), FACTOR);
    }

    // 3. Overflow (`a * FACTOR` -> Panic 0x11) vs stateful helper custom revert (`StepHalted`),
    //    plus div-by-zero (`Panic 0x12`) when `index + delta == 0`.
    function guardedScaleDown(uint256 a, bool halt, uint256 delta) external returns (uint256) {
        return (a * FACTOR) / _guardedStep(halt, delta);
    }

    // 4. Multi-arg helper call: `b * _guardedStep` vs reverting sibling `_denomCheck(d)`.
    function guardedScaleUp(uint256 b, bool halt, uint256 delta, uint256 d)
        external
        returns (uint256)
    {
        return _ceilDiv(b * _guardedStep(halt, delta), _denomCheck(d));
    }

    // 5. Mutable storage read on left vs helper mutation on right (`via-IR` pre-call, `legacy` post-call).
    function mulIndexBeforeStep() external returns (uint256) {
        return index * stepCounter();
    }

    // 6. Helper mutation on left vs mutable storage read on right (`via-IR` post-call, `legacy` pre-call).
    function mulStepBeforeIndex() external returns (uint256) {
        return stepCounter() * index;
    }

    // 7. Checked `+`, `-`, `%` with stateful operands on both sides.
    function arithMix(uint256 extra) external returns (uint256) {
        uint256 sum = index + _stepBeta(false);
        uint256 diff = (_stepAlpha(false) + extra) - index;
        return (sum + diff) % _guardedStep(false, 3);
    }

    // 8. Unchecked `+`, `-`, `*` across via-IR and legacy (`rawArithmetic` path on legacy).
    function uncheckedDiffBoth(bool failL, bool failR) external returns (uint256) {
        unchecked {
            return (_stepAlpha(failL) - _stepBeta(failR)) + (index * _guardedStep(false, 1));
        }
    }

    // 9. Signed arithmetic with a stateful helper operand.
    function signedScaleAdd(int256 delta) external returns (int256) {
        int256 bumped = int256(_guardedStep(false, 5));
        return (signedOffset + delta) + bumped;
    }

    // 10. Multi-arg calls: two stateful helpers, state-read + stateful, writable-local + stateful,
    //     void multi-arg helper, and multi-return helper.
    function callOrderProbe(uint256 mode, uint256 seed, bool failL, bool failR)
        external
        returns (uint256)
    {
        if (mode == 0) {
            return _combinePair(_stepAlpha(failL), _stepBeta(failR));
        }
        if (mode == 1) {
            return _combinePair(index, _guardedStep(failR, 10));
        }
        if (mode == 2) {
            return _combinePair(_guardedStep(failL, 10), index);
        }
        if (mode == 3) {
            uint256 localAcc = seed;
            localAcc += 5;
            return _combinePair(localAcc, _guardedStep(failR, 10));
        }
        if (mode == 4) {
            _recordPair(_stepAlpha(failL), _stepBeta(failR));
            return lastUpdated;
        }
        (uint256 u, uint256 v) = _splitPair(_stepAlpha(failL), _denomCheck(seed));
        return u * 1_000 + v;
    }

    // 11. Short-circuit `&&` and `||` with stateful / reverting right-hand operands.
    function shortCircuitProbe(bool useOr, bool lhs, bool failRhs, bool rhsVal)
        external
        returns (bool)
    {
        if (useOr) {
            return lhs || _stepFlag(failRhs, rhsVal);
        }
        return lhs && _stepFlag(failRhs, rhsVal);
    }

    function readState() external view returns (uint256, uint256, uint256, int256) {
        return (index, lastUpdated, trace, signedOffset);
    }
}
