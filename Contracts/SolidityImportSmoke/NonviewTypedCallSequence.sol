// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// State-changing (`nonpayable`) typed interface calls with return values (#2842): a
// parameterless call returning one word, results that are ignored, a multi-word static
// return and a conditional whose taken arm makes the call. Every entry point reads `total`
// after the call, which a re-entering callee writes through `poke`, and writes `seen`.
// `check_nonview_typed_call.py` runs it A/B/C against `ReentrantCallbackHook` accounts.

interface INonviewTarget {
    function next() external returns (uint256);
    function flag() external returns (bool);
    function pair() external returns (uint256, address);
    function peek() external view returns (uint256);
}

contract NonviewTypedCallSequence {
    error Refused(uint256 code);

    uint256 public total;
    uint256 public seen;

    function poke(uint256 value) external {
        total = value;
    }

    function refuse() external pure {
        revert Refused(9);
    }

    function zeroParam(address target) external {
        uint256 result = INonviewTarget(target).next();
        seen = total + result;
    }

    function ignoredWord(address target) external {
        INonviewTarget(target).next();
        seen = total + 1;
    }

    function ignoredBool(address target) external {
        INonviewTarget(target).flag();
        seen = total + 2;
    }

    function multiWord(address target) external {
        (uint256 first, address second) = INonviewTarget(target).pair();
        seen = total + first + uint160(second);
    }

    function conditional(address target, bool taken) external {
        uint256 value = taken ? INonviewTarget(target).next() : INonviewTarget(target).peek();
        seen = total + value;
    }
}
