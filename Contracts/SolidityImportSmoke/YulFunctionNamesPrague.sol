// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Before Osaka `clz` is no builtin: these blocks call their own function (#3333).
contract YulFunctionNamesPrague {
    uint256 internal total;

    function asValue(uint256 x) external pure returns (uint256 r) {
        assembly {
            function clz(t) -> u { u := add(t, 1) }
            r := clz(x)
        }
    }

    function nested(uint256 x) external pure returns (uint256 r, uint256 s) {
        assembly {
            function clz(t) -> u { u := mul(t, 3) }
            function twice(t) -> u { u := clz(clz(t)) }
            r := add(clz(x), clz(3))
            s := twice(x)
        }
    }

    // Each block has a function of its own.
    function perBlock(uint256 x) external pure returns (uint256 r, uint256 s) {
        assembly {
            { function clz(t) -> u { u := add(t, 1) } r := clz(x) }
            { function clz(t) -> u { u := add(t, 2) } s := clz(x) }
        }
        assembly {
            function clz(t) -> u { u := xor(t, 5) }
            r := add(mul(r, 7), clz(s))
        }
    }

    // `clz_fn` is taken by another function and by a variable.
    function nextToSimilarNames(uint256 x) external pure returns (uint256 r, uint256 s) {
        assembly {
            function clz(t) -> u { u := add(t, 1) }
            function clz_fn(t) -> u { u := add(t, 100) }
            let clz_fn_ := 9
            r := add(clz(x), clz_fn_)
            s := clz_fn(x)
        }
    }

    function addToTotal(uint256 v) internal returns (uint256 r) {
        assembly {
            function clz(t) -> u {
                sstore(total.slot, add(sload(total.slot), t))
                u := sload(total.slot)
            }
            r := clz(v)
        }
    }

    function writesStorage(uint256 x) external returns (uint256 r, uint256 s) {
        r = addToTotal(x);
        s = addToTotal(1);
    }
}
