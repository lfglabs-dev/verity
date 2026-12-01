// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Loops the importer must refuse: it lowers a Yul `for` loop onto a bounded model loop, so a loop
// whose counter cannot be proved to reach the condition's exit value, whose bound or counter is
// written inside the loop, or whose counter step can wrap past the bound cannot be imported at
// all. `break`, `continue` and `leave` are not lowered yet either: approximating them would
// silently change the returned value.

contract UnboundedLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } 1 { i := add(i, 1) } { r := add(r, 1) }
        }
        return r;
    }
}

contract BoundMutatedLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } lt(i, x) { i := add(i, 1) } {
                x := add(x, 1)
                r := add(r, i)
            }
        }
        return r;
    }
}

contract CounterTwiceLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } { i := add(i, 1) }
        }
        return r;
    }
}

contract WrapUnsafeLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } lt(i, x) { } { i := add(i, 32) }
        }
        return r;
    }
}

contract UnderflowUnsafeLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { } gt(x, 0) { } {
                r := add(r, x)
                x := sub(x, 2)
            }
        }
        return r;
    }
}

contract InclusiveDynamicLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { } iszero(gt(r, x)) { } { r := add(r, 1) }
        }
        return r;
    }
}

contract EffectfulBoundLoopC {
    function run(uint256 x) external view returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } lt(i, extcodesize(0x1234)) { i := add(i, 1) } { r := add(r, i) }
        }
        return r;
    }
}

contract BreakLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                r := add(r, i)
                if eq(i, 2) { break }
            }
        }
        return r;
    }
}

contract ContinueLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                if eq(i, 2) { continue }
                r := add(r, i)
            }
        }
        return r;
    }
}

contract EqualityGuardLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } eq(i, 0) { i := sub(i, 1) } { r := add(r, 1) }
        }
        return r;
    }
}

contract NegatedConjunctionLoopC {
    function run(uint256 x) external pure returns (uint256) {
        uint256 r = x;
        assembly {
            for { let i := 0 } iszero(and(gt(i, 2), gt(i, 4))) { i := add(i, 1) } { r := add(r, 1) }
        }
        return r;
    }
}
