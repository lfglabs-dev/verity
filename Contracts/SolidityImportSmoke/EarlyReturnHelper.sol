// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A body that returns on one path and reverts on another: the block is not unconditionally
// reverting, so the caller keeps running after the call. The single statements of the helper
// (`if (a == 0) return 7;` then `revert Late(a);`) sit in the same block, so a definite-revert
// analysis that asks "does any statement here revert?" instead of walking the block in order
// rejects the caller's statement after the call.
contract EarlyReturnHelperFixture {
    error Late(uint256 value);

    uint256 public last;

    function pick(uint256 a) internal pure returns (uint256) {
        if (a == 0) return 7;
        revert Late(a);
    }

    // The caller continues after a call that returns on one path and reverts on another.
    function run(uint256 a) external returns (uint256) {
        uint256 v = pick(a);
        last = v;
        return v;
    }

    // A void helper that returns on one path and reverts on another, called as a statement:
    // the root walk asks `stmtAlwaysReverts` about the call itself.
    function gate(uint256 a) internal pure {
        if (a == 0) return;
        revert Late(a);
    }

    function pass(uint256 a) external returns (uint256) {
        gate(a);
        last = 9;
        return last;
    }

    // A scalar-returning helper that declares a low-level call's results: the declaration
    // binds its whole statement sequence inside the helper body.
    function peek(address token, uint256 a) internal returns (uint256) {
        (bool ok, bytes memory data) = token.call(abi.encodeWithSelector(bytes4(0x12345678), a));
        if (!ok) return 0;
        return data.length;
    }

    function poke(address token, uint256 a) external returns (uint256) {
        uint256 n = peek(token, a);
        last = n;
        return n;
    }

    // The same two statements in a root body: a `return` guarded by `if`, then a trailing revert.
    function tail(uint256 a) external returns (uint256) {
        if (a == 0) return 1;
        revert Late(a);
    }
}
