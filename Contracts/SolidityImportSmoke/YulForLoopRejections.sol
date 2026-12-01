// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Verbatim reproduction contract from issue #3049, plus base-contract private-variable shadowing
// and located fail-closed rejection controls for `YulForLoop`.

contract MathLoopExample {
    uint256 internal constant SCALE = 1e18;

    function powFixed(uint256 x, uint256 n) external pure returns (uint256 z) {
        if (x == 0) {
            return n == 0 ? SCALE : 0;
        }
        z = (n % 2 == 0) ? SCALE : x;
        assembly {
            let half := div(SCALE, 2)
            for { n := div(n, 2) } n { n := div(n, 2) } {
                let xx := mul(x, x)
                if iszero(eq(div(xx, x), x)) { revert(0, 0) }
                let xxRound := add(xx, half)
                if lt(xxRound, xx) { revert(0, 0) }
                x := div(xxRound, SCALE)
                if mod(n, 2) {
                    let zx := mul(z, x)
                    if and(iszero(iszero(x)), iszero(eq(div(zx, x), z))) { revert(0, 0) }
                    let zxRound := add(zx, half)
                    if lt(zxRound, zx) { revert(0, 0) }
                    z := div(zxRound, SCALE)
                }
            }
        }
    }
}

contract ShadowPrivateBase {
    uint256 private x;
    uint256 private y;
}

contract ShadowPrivateChild is ShadowPrivateBase {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let x := 0 } lt(x, and(k, 7)) { x := add(x, 1) } {
                let y := mul(x, 4)
                r := add(r, add(x, y))
            }
        }
    }
}

contract BreakInForC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, k) { i := add(i, 1) } {
                if eq(i, 2) { break }
                r := add(r, i)
            }
        }
    }
}

contract ContinueInForC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, k) { i := add(i, 1) } {
                if eq(i, 1) { continue }
                r := add(r, i)
            }
        }
    }
}

contract LeaveInFuncInForC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, k) { i := add(i, 1) } {
                function helper() { leave }
                r := add(r, i)
            }
        }
    }
}

contract NonTerminatingEmptyPostC {
    function run(uint256 n) external pure returns (uint256 r) {
        assembly {
            for {} n {} { r := add(r, 1) }
        }
    }
}

contract DivByOneC {
    function run(uint256 n) external pure returns (uint256 r) {
        assembly {
            for {} n { n := div(n, 1) } { r := add(r, 1) }
        }
    }
}

contract ShrByZeroC {
    function run(uint256 n) external pure returns (uint256 r) {
        assembly {
            for {} n { n := shr(0, n) } { r := add(r, 1) }
        }
    }
}

contract ReversedShrArgsC {
    function run(uint256 n) external pure returns (uint256 r) {
        assembly {
            for {} n { n := shr(n, 1) } { r := add(r, 1) }
        }
    }
}

contract NegatedZeroCondC {
    function run(uint256 n) external pure returns (uint256 r) {
        assembly {
            for {} iszero(n) { n := div(n, 2) } { r := add(r, 1) }
        }
    }
}

contract BodyMutatesDivVarC {
    function run(uint256 n) external pure returns (uint256 r) {
        assembly {
            for { n := div(n, 2) } n { n := div(n, 2) } { n := add(n, 1) }
        }
    }
}

contract BodyMutatesAscCounterC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, k) { i := add(i, 1) } { i := add(i, 1) }
        }
    }
}

contract BodyMutatesAscBoundC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, k) { i := add(i, 1) } { k := add(k, 1) }
        }
    }
}

contract WrappingStrideC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, k) { i := add(i, 2) } { r := add(r, i) }
        }
    }
}

contract SelfDependentBoundC {
    function run() external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, add(i, 1)) { i := add(i, 1) } { r := add(r, 1) }
        }
    }
}

contract DirtyFreePtrInForC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, and(k, 3)) { i := add(i, 1) } {
                mstore(0x40, 0x80)
                r := add(r, i)
            }
        }
    }
}

contract ReadFreePtrInForC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, and(k, 3)) { i := add(i, 1) } {
                let p := mload(0x40)
                r := add(r, p)
            }
        }
    }
}

contract ExternalStaticcallInForC {
    function run(address target, uint256 k) external view returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, and(k, 3)) { i := add(i, 1) } {
                let ok := staticcall(gas(), target, 0, 0, 0, 0)
                r := add(r, ok)
            }
        }
    }
}

contract ConditionalScratchRevertAfterForC {
    function run(uint256 k) external pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, k) { i := add(i, 1) } {
                mstore(0, 0xdeadbeef)
            }
            revert(0x1c, 4)
        }
    }
}

contract DirtyAddressLegacyInForC {
    function run(uint256 x, uint256 k) external pure returns (bool) {
        address addrLocal;
        assembly {
            for { let i := 0 } lt(i, and(k, 3)) { i := add(i, 1) } {
                addrLocal := add(x, i)
            }
        }
        return addrLocal == address(1);
    }
}

contract DirtyAddressReadViaIrInForC {
    function run(uint256 x, uint256 k) external pure returns (uint256 r) {
        address addrLocal;
        assembly {
            for { let i := 0 } lt(i, and(k, 3)) { i := add(i, 1) } {
                addrLocal := add(x, i)
                r := add(r, addrLocal)
            }
        }
    }
}

contract NestedHelperPostShadowsDivConstC {
    function outerHelper(uint256 k, uint256 n) internal pure returns (uint256) {
        return innerHelper(n) + k;
    }

    function innerHelper(uint256 n) internal pure returns (uint256 r) {
        assembly {
            for {} n { let k := 1  n := div(n, k) } { r := add(r, 1) }
        }
    }

    function run(uint256 n) external pure returns (uint256) {
        return outerHelper(2, n);
    }
}

contract NestedHelperPostShadowsAscStepC {
    function outerHelper(uint256 k, uint256 bound) internal pure returns (uint256) {
        return innerHelper(bound) + k;
    }

    function innerHelper(uint256 bound) internal pure returns (uint256 r) {
        assembly {
            for { let i := 0 } lt(i, bound) { let k := 2  i := add(i, k) } { r := add(r, 1) }
        }
    }

    function run(uint256 bound) external pure returns (uint256) {
        return outerHelper(1, bound);
    }
}
