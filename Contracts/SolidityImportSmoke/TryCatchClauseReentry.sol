// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IClauseHook {
    function poke(uint256 x) external;
}

/// External `try` with typed catch clauses whose callee calls this contract back
/// (`ReentrantCallbackHook`): the callback commits, reverts with `Error(string)`, panics, or
/// commits before the hook reverts with no data. The hook bubbles a failed callback's exact
/// revert data, so each clause is reached through re-entry, and every write and log of the
/// failed callee frame (the callback's included) is rolled back while the caller's own
/// earlier write persists.
contract TryCatchClauseReentry {
    event Clause(uint256 kind, uint256 info);

    uint256 private count;
    uint256 private callbacks;
    uint256 private last;

    /// All three clause kinds.
    function probe(address hook, uint256 x) external returns (uint256 r) {
        count += 1;
        try IClauseHook(hook).poke(x) {
            r = 1;
        } catch Error(string memory reason) {
            last = bytes(reason).length;
            emit Clause(2, bytes(reason).length);
            r = 2;
        } catch Panic(uint256 code) {
            last = code;
            emit Clause(3, code);
            r = 3;
        } catch (bytes memory data) {
            last = data.length;
            emit Clause(4, data.length);
            r = 4;
        }
    }

    /// `Error(string)` alone: other failures are re-raised with their return data.
    function probeError(address hook, uint256 x) external returns (uint256 r) {
        count += 1;
        try IClauseHook(hook).poke(x) {
            r = 1;
        } catch Error(string memory reason) {
            last = 100 + bytes(reason).length;
            r = 2;
        }
    }

    /// Callbacks.
    function enter() external {
        callbacks += 1;
        emit Clause(9, callbacks);
    }

    function enterThenFail() external {
        callbacks += 1;
        revert("callback failed");
    }

    function enterThenPanic() external {
        callbacks += 1;
        last = callbacks - (callbacks + 1);
    }

    function read() external view returns (uint256, uint256, uint256) {
        return (count, callbacks, last);
    }
}
