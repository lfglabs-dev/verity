// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A Yul `leave` exits the innermost user-defined Yul function immediately: the return variables
// keep the values they already hold, and every remaining statement of that function is skipped —
// the rest of any enclosing block, `if` body or `switch` arm, and the remaining body, `post` block
// and condition re-tests of every enclosing `for` loop. These functions pin the parts a naive
// lowering gets wrong: `leave` becoming a `break` (which only leaves one loop), a no-op, a return
// that loses the values assigned before it, or a function exit that also drops the caller's
// statements after the call. `stored` and `last` are the only state variables.
contract YulLeaveOneSlot {
    uint256 internal stored;
    uint256 internal last;

    /// `leave` keeps the return value assigned before it and skips the assignment after it; the
    /// caller's `add(f(x), 10000)` still runs after the call.
    function leaveBasic(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                out := add(v, 1)
                if eq(v, 0) { leave }
                out := add(out, 1000)
            }
            r := add(f(x), 10000)
        }
    }

    /// `leave` before any assignment returns the default `0` return value, not the one the skipped
    /// statements would have written.
    function leaveDefaultReturn(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                if eq(v, 0) { leave }
                out := 5
            }
            r := f(x)
        }
    }

    /// `leave` inside a standalone `{ ... }` block skips the rest of that block and the statements
    /// after it in the function.
    function leaveInNestedBlock(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                out := 7
                {
                    if eq(v, 0) { leave }
                    out := add(out, 1)
                }
                out := add(out, 100)
            }
            r := f(x)
        }
    }

    /// `leave` under two `if`s skips every enclosing tail in the function.
    function leaveInNestedIf(uint256 x, uint256 y) external pure returns (uint256 r) {
        assembly {
            function f(v, w) -> out {
                out := 1
                if eq(v, 0) {
                    if eq(w, 0) { leave }
                    out := add(out, 10)
                }
                out := add(out, 100)
            }
            r := f(x, y)
        }
    }

    /// `leave` inside a `switch` arm skips the statements after the switch.
    function leaveInSwitch(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                out := 2
                switch v
                case 0 { leave }
                case 1 { out := add(out, 10) }
                default { out := add(out, 100) }
                out := add(out, 1000)
            }
            r := f(x)
        }
    }

    /// `leave` inside a `for` loop body after the accumulator moved: the rest of the body, the
    /// loop's `post` block (`+10`), every later iteration and the statement after the loop
    /// (`+1000`) are all skipped.
    function leaveFromLoop(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                for { let i := 0 } lt(i, 3) { i := add(i, 1) out := add(out, 10) } {
                    if eq(i, v) { leave }
                    out := add(out, 1)
                }
                out := add(out, 1000)
            }
            r := f(x)
        }
    }

    /// `leave` inside an inner loop exits the outer loop too: the inner tail, both `post` blocks,
    /// the outer tail and the statement after the loops are skipped.
    function leaveFromNestedLoop(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                for { let i := 0 } lt(i, 2) { i := add(i, 1) out := add(out, 100) } {
                    for { let j := 0 } lt(j, 2) { j := add(j, 1) out := add(out, 10) } {
                        if eq(add(i, j), v) { leave }
                        out := add(out, 1)
                    }
                    out := add(out, 5)
                }
                out := add(out, 1000)
            }
            r := f(x)
        }
    }

    /// `leave` in the loop's `post` block skips the rest of that `post` block, the condition
    /// re-test and every later iteration, and exits the function.
    function leaveFromForPost(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                for { let i := 0 } lt(i, 3) { i := add(i, 1) out := add(out, 10) if eq(i, v) { leave } } {
                    out := add(out, 1)
                }
                out := add(out, 1000)
            }
            r := f(x)
        }
    }

    /// `leave` next to `break` in one loop: `leave` exits the function where `break` would only
    /// have left the loop (and then added `1000`).
    function leaveWithBreak(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                for { let i := 0 } lt(i, 4) { i := add(i, 1) out := add(out, 10) } {
                    if eq(i, v) { leave }
                    if eq(i, 2) { break }
                    out := add(out, 1)
                }
                out := add(out, 1000)
            }
            r := f(x)
        }
    }

    /// `leave` next to `continue` in one loop: a continuing iteration still runs `post`, a leaving
    /// one does not.
    function leaveWithContinue(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                for { let i := 0 } lt(i, 3) { i := add(i, 1) out := add(out, 10) } {
                    if eq(i, 1) { continue }
                    if eq(i, v) { leave }
                    out := add(out, 1)
                }
                out := add(out, 1000)
            }
            r := f(x)
        }
    }

    /// `leave` in a loop that also writes storage: the update before it holds, the one after it and
    /// the post-loop update are skipped.
    function leaveFromLoopAfterStore(uint256 x) external returns (uint256) {
        assembly {
            function f(v) {
                for { let i := 0 } lt(i, 3) { i := add(i, 1) } {
                    sstore(0, add(sload(0), 1))
                    if eq(i, v) { leave }
                    sstore(0, add(sload(0), 100))
                }
                sstore(0, add(sload(0), 1000))
            }
            f(x)
        }
        return stored;
    }

    /// A `0`-return Yul function called as a statement: `leave` skips its second `sstore` while the
    /// caller's next call still runs.
    function leaveVoidFunction(uint256 x) external returns (uint256) {
        assembly {
            function f(v) {
                sstore(0, add(sload(0), 1))
                if eq(v, 0) { leave }
                sstore(0, add(sload(0), 10))
            }
            f(x)
            f(1)
        }
        return stored;
    }

    /// `leave` in an inner function exits only that function: the caller continues after its call.
    function leaveInCalledFunction(uint256 x) external pure returns (uint256 r) {
        assembly {
            function inner(v) -> out {
                out := add(v, 1)
                if eq(v, 0) { leave }
                out := add(out, 100)
            }
            function outer(v) -> out {
                out := inner(v)
                out := add(out, 1000)
            }
            r := outer(x)
        }
    }

    /// A Yul function body sees its own `let`s and the assembly block's entry names, never the
    /// caller's Yul locals: the inner `i` is the function's own `9`, the caller's `i` stays `100`.
    function leaveScopeIsolation(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                let i := 9
                out := add(v, i)
                if eq(v, 0) { leave }
                out := add(out, 1)
            }
            r := f(x)
            let i := 100
            r := add(r, i)
        }
    }

    /// Yul evaluates call arguments right to left: the second `bump()` runs first, so `pick`
    /// receives `a = 2` and `b = 1` and returns `201` (left to right would give `102`).
    function leaveRightToLeftArgs() external returns (uint256 r) {
        assembly {
            function bump() -> out {
                sstore(0, add(sload(0), 1))
                out := sload(0)
            }
            function pick(a, b) -> out {
                out := add(mul(a, 100), b)
            }
            r := pick(bump(), bump())
            sstore(1, r)
        }
    }

    /// The last value `leaveRightToLeftArgs` stored.
    function lastResult() external view returns (uint256) {
        return last;
    }

    /// The parameters are bound as each argument's own effects finish, right to left: the second
    /// argument (`sload(0)`) is captured before the first (`change()`) writes slot 0, so `pick` sees
    /// `b = 7` and leaves with it — a lowering that evaluated the value after the other argument's
    /// prelude returns `9`.
    function leaveRightToLeftRead() external returns (uint256 r) {
        assembly {
            function change() -> v {
                sstore(0, 9)
                v := 1
            }
            function pick(a, b) -> v {
                v := b
                if a { leave }
                v := 100
            }
            sstore(0, 7)
            r := pick(change(), sload(0))
        }
    }

    /// A function declared *after* its call inside another function's body: the body registers the
    /// functions of its own block, so the forward declaration is visible (`inner(3)` is `3`, then
    /// `+ 10`).
    function leaveInForwardNestedFunction(uint256 x) external pure returns (uint256 r) {
        assembly {
            function outer(a) -> v {
                v := inner(a)
                function inner(i) -> o {
                    o := i
                    if i { leave }
                    o := 2
                }
                v := add(v, 10)
            }
            r := outer(x)
        }
    }

    /// A two-result function: `let u, v := pair(x)` keeps both words, the assigned one and the
    /// default zero the `leave` skipped.
    function leaveMultiReturn(uint256 x) external pure returns (uint256 r) {
        assembly {
            function pair(a) -> u, v {
                u := add(a, 1)
                if eq(a, 0) { leave }
                v := add(a, 2)
            }
            let u, v := pair(x)
            r := add(u, mul(v, 1000))
        }
    }

    /// The same call assigned to two existing Yul variables.
    function leaveMultiReturnAssign(uint256 x) external pure returns (uint256 r) {
        assembly {
            function pair(a) -> u, v {
                u := add(a, 1)
                if eq(a, 0) { leave }
                v := add(a, 2)
            }
            let u := 0
            let v := 0
            u, v := pair(x)
            r := add(u, mul(v, 1000))
        }
    }

    /// `leave` in a `for` loop's initialization block: the whole loop — including the first
    /// condition read, which reads the `let i := 0` declared *after* the exit — is skipped, and the
    /// post-loop statement is fenced with it.
    function leaveFromForPre(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                for { if eq(v, 0) { leave } let i := 0 } lt(i, 2) { i := add(i, 1) out := add(out, 10) } {
                    out := add(out, 1)
                }
                out := add(out, 1000)
            }
            r := f(x)
        }
    }

    /// The same loop with an observable `post` block: `stored` counts the iterations that ran, so a
    /// pre-block `leave` leaves it at zero.
    function leaveFromForPreStore(uint256 x) external returns (uint256) {
        assembly {
            function f(v) {
                for { if eq(v, 0) { leave } let i := 0 } lt(i, 2) { i := add(i, 1) sstore(0, add(sload(0), 10)) } {
                    sstore(0, add(sload(0), 1))
                }
                sstore(0, add(sload(0), 1000))
            }
            f(x)
        }
        return stored;
    }

    /// The zero slot at `0x60` is cleared again before the `leave`, so every path out of the block
    /// is clean: the positive control for the zero-slot refusal in `YulLeaveRejections.sol`.
    function cleanZeroSlotBeforeLeave(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                mstore(0x60, 1)
                mstore(0x60, 0)
                if eq(v, 0) { leave }
                out := add(v, 10)
            }
            r := f(x)
        }
    }

    /// Two conditional exits in a loop's `init`: whichever fires first stops the loop, and the
    /// second one is reached only on the fallthrough path.
    function leaveFromForPreTwice(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> z {
                z := 7
                let i := 0
                for { if iszero(v) { leave } if eq(v, 1) { leave } } lt(i, 2) { i := add(i, 1) } {
                    z := add(z, 1)
                }
                z := add(z, 100)
            }
            r := f(x)
        }
    }

    /// Two sequential loops that both declare `i` in `init`: each `let` is scoped to its own loop,
    /// so the second declaration is legal and starts from `x`.
    function siblingLoopLocals(uint256 x) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 2) { i := add(i, 1) } { r := add(r, 1) }
            for { let i := x } lt(i, 2) { i := add(i, 1) } { r := add(r, 10) }
        }
    }

    /// The same two loops with the second counter renamed: the control for `siblingLoopLocals`.
    function siblingLoopRenamed(uint256 x) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 2) { i := add(i, 1) } { r := add(r, 1) }
            for { let j := x } lt(j, 2) { j := add(j, 1) } { r := add(r, 10) }
        }
    }

    /// A bare `let` in a sibling `if` after a loop that declared the same name.
    function siblingBlockLocal(uint256 x) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, 2) { i := add(i, 1) } { r := add(r, 1) }
            if x { let i := 10 r := add(r, i) }
        }
    }

    /// A second loop that reuses the first loop's counter name, in a function whose first loop has a
    /// conditional `leave`.
    function siblingLoopAfterLeave(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> z {
                for { let i := 0 if eq(v, 3) { leave } } lt(i, 2) { i := add(i, 1) } { z := add(z, 1) }
                for { let i := v } lt(i, 2) { i := add(i, 1) } { z := add(z, 10) }
            }
            r := f(x)
        }
    }

    /// A `let` declared *after* both conditional exits in `init` is still in scope for the
    /// condition, the body and the `post` block of the loop it guards — the code that follows the
    /// exits runs inside their fence.
    function leaveFromForLateLocal(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> z {
                for { if iszero(v) { leave } if eq(v, 1) { leave } let i := 0 } lt(i, 2) {
                    i := add(i, 1)
                } {
                    z := add(z, 1)
                }
            }
            r := f(x)
        }
    }

    /// A `let` declared before the loop's conditional exit stays live — and assignable — in the
    /// condition, the body and the `post` block of the loop it guards.
    function leaveFromForPrefixLocal(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> z {
                for { let i := 0 if iszero(v) { leave } } lt(i, 2) { i := add(i, 1) } {
                    z := add(z, 1)
                }
            }
            r := f(x)
        }
    }

    /// The condition read on every path out of the loop, with the reads themselves observable:
    /// `x = 0` leaves in `init` (nothing read), `x = 1` leaves in the body and `x = 2` in the `post`
    /// block after one full iteration (slot 10 read once), and `x = 3` exhausts the counter (slots
    /// 10, 11, 12 read, the last one with the counter already at its limit). Yul's `for` puts the
    /// `post` block first: `for { init } cond { post } { body }`.
    function leaveConditionReads(uint256 x) external view returns (uint256 r) {
        assembly {
            function f(v) -> z {
                for { if iszero(v) { leave } let i := 0 } and(lt(i, 2), sload(add(10, i))) {
                    if eq(v, 2) { leave }
                    i := add(i, 1)
                } {
                    if eq(v, 1) { leave }
                    z := add(z, 1)
                }
            }
            r := f(x)
        }
    }

    /// The free-memory pointer saved and restored before the conditional exit: the positive control
    /// for the refusal in `YulLeaveRejections.sol`.
    function cleanPtrBeforeLeave(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> z {
                let p := mload(0x40)
                mstore(0x40, 0x80)
                mstore(0x40, p)
                if iszero(v) { leave }
                z := 17
            }
            r := f(x)
        }
    }

    /// The scratch word the block wrote is cleared again before the `leave`, so every path out of
    /// the block is clean: the positive control for the dirty-slot refusals in
    /// `YulLeaveRejections.sol`.
    function cleanBeforeLeave(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(v) -> out {
                mstore(0, 0xdeadbeef)
                mstore(0, 0)
                if eq(v, 0) { leave }
                out := add(v, 10)
            }
            r := f(x)
        }
    }

    /// The caller's scratch base and the callee's parameter have disjoint lexical scopes.
    function leaveWithScratchBase(uint256 x) external pure returns (uint256 r) {
        assembly {
            function f(m) -> z {
                z := 7
                if iszero(m) { leave }
                z := add(m, 10)
            }
            {
                let m := mload(0x40)
                mstore(m, 1)
                r := f(x)
                r := add(r, iszero(keccak256(m, 32)))
            }
        }
    }
}
