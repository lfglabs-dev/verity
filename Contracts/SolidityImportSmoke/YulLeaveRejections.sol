// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// User-defined Yul functions are inlined, so the importer refuses what inlining cannot represent:
// recursion (direct or mutual), a `leave` in a `for` loop's initialization block (the loop would
// still have to be fenced), and a `leave` whose skipped statements would have restored the zero slot
// or the free-memory pointer. Everything after a `leave` is fenced but still lowered, so an
// unsupported statement there fails closed at its own node instead of disappearing with the code.
// `YulLeaveOneSlot.sol` carries the positive controls: `cleanBeforeLeave` restores the zero slot
// first and imports.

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
        assembly {
            function f(v) -> out {
                mstore(0x60, 1)
                if eq(v, 0) { leave }
                mstore(0x60, 0)
                out := v
            }
            r := f(x)
        }
    }
}

contract FreePointerLeaveC {
    function run(uint256 x) external returns (uint256 r) {
        assembly {
            function f(v) -> out {
                let p := mload(0x40)
                if eq(v, 0) { leave }
                mstore(0x40, add(p, 0x20))
                out := v
            }
            r := f(x)
        }
    }
}

contract UnboundedLeaveLoopC {
    function run(uint256 x) external returns (uint256 r) {
        assembly {
            function f(a) -> out {
                for { let i := 0 } 1 { i := add(i, 1) } {
                    if eq(i, a) { leave }
                }
            }
            r := f(x)
        }
    }
}

contract LeaveInForPreC {
    function run(uint256 x) external returns (uint256 r) {
        assembly {
            function f(v) -> out {
                for { if eq(v, 0) { leave } let i := 0 } lt(i, 2) { i := add(i, 1) } {
                    out := add(out, 1)
                }
            }
            r := f(x)
        }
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
