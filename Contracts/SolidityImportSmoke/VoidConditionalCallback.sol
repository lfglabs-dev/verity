// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Generic void conditional expression statements: `cond ? f(...) : g(...)` with stateful
/// condition evaluation, function-valued callback arguments, loops and reverts.
contract VoidConditionalCallbackFixture {
    uint256 public counter;
    uint256 public condCalls;

    error Bad();

    function flag() internal returns (bool) {
        condCalls += 1;
        return counter == 0;
    }

    function inc(uint256 amount) internal {
        counter += amount;
    }

    function bump(uint256 amount) internal {
        counter += amount * 2;
    }

    function fail() internal {
        revert Bad();
    }

    function tally(uint256 n) internal {
        for (uint256 i = 0; i < n; ++i) {
            counter += i;
        }
    }

    function applyAll(function(uint256) internal cb, uint256 n) internal {
        for (uint256 i = 0; i < n; ++i) {
            cb(i);
        }
    }

    function addOne(uint256 x) internal {
        counter += x + 1;
    }

    function addTwo(uint256 x) internal {
        counter += x + 2;
    }

    function ternaryCall() external {
        flag() ? inc(3) : bump(5);
    }

    function setCounter(uint256 value) external {
        counter = value;
    }

    function chooseLoop(bool go, uint256 n) external {
        go ? tally(n) : fail();
    }

    function chooseCallback(bool first, uint256 n) external {
        first ? applyAll(addOne, n) : applyAll(addTwo, n);
    }
}
