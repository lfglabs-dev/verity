// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// The importer inlines non-recursive Yul functions. Direct and mutual recursion are rejected,
// as is a `leave` that skips a required zero-slot or free-memory-pointer restore.
// `YulLeaveOneSlot.sol` has the corresponding positive controls: `cleanZeroSlotBeforeLeave`
// and `cleanPtrBeforeLeave` perform the restore before the conditional exit.
// Code after a `leave` is guarded but still lowered, so unsupported statements there get
// a diagnostic at their own source location. The loop-bound, loop-condition and operand-order
// restrictions also apply inside an inlined function.

contract DirectRecursionC {
    function run(uint256 x) external returns (uint256 r) {
        assembly {
            function f(v) -> out {
                out := v
                if lt(v, 10) { out := f(add(v, 1)) }
            }
            r := f(x)
        }
    }
}

contract MutualRecursionC {
    function run(uint256 x) external returns (uint256 r) {
        assembly {
            function a(v) -> out { out := b(v) }
            function b(v) -> out { out := a(v) }
            r := a(x)
        }
    }
}

contract ZeroSlotLeaveC {
    function run(uint256 x) external returns (uint256 r) {
        assembly { function f(v) -> out { mstore(0x60, 1) if eq(v, 0) { leave } mstore(0x60, 0) out := v } r := f(x) }
    }
}

// The free-memory pointer is saved and dirtied before the conditional exit and restored only after
// it, so the `leave` path returns with the pointer still dirty: refused. `cleanPtrBeforeLeave` in
// `YulLeaveOneSlot.sol` is the same function with the restore moved before the exit.
contract FreePointerLeaveC {
    function run(uint256 x) external returns (uint256 r) {
        assembly { function f(v)->o { let p := mload(0x40) mstore(0x40,0x80) if iszero(v) { leave } mstore(0x40,p) } r := f(x) }
    }
}

contract UnboundedLeaveLoopC {
    function run(uint256 x) external returns (uint256 r) {
        assembly { function f(a) -> out { for { let i := 0 } 1 { i := add(i, 1) } { if eq(i, a) { leave } } } r := f(x) }
    }
}

contract DeadUnsupportedAfterLeaveC {
    function run(uint256 x) external returns (uint256 r) {
        assembly {
            function f(v) -> out {
                if eq(v, 0) { leave }
                invalid()
            }
            r := f(x)
        }
    }
}

contract FnCallInForCondC {
    function run(uint256 x) external returns (uint256 r) {
        assembly {
            function step(v) -> out { out := add(v, 1) }
            for { let i := 0 } lt(i, step(x)) { i := add(i, 1) } { r := add(r, 1) }
        }
    }
}

contract StatefulSiblingBuiltinC {
    function run(uint256 x) external returns (uint256 r) {
        assembly {
            function bump() -> out {
                sstore(0, add(sload(0), 1))
                out := sload(0)
            }
            r := add(bump(), bump())
        }
    }
}
