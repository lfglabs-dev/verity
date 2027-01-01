// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Before Cancun `mcopy`, `tload`, `tstore` and `blobhash` are no builtins: these blocks call
/// their own functions (#3333).
contract YulFunctionNamesShanghai {
    uint256 internal stored;

    struct Pair {
        uint256 a;
        uint256 b;
    }

    function transientNames(uint256 x) external returns (uint256 r, uint256 s) {
        assembly {
            function tstore(k, v) { sstore(k, add(v, 1)) }
            function tload(k) -> v { v := mul(k, 3) }
            tstore(stored.slot, x)
            r := tload(x)
        }
        s = stored;
    }

    function tstoreWithResult(uint256 x) external pure returns (uint256 r) {
        assembly {
            function tstore(a, b) -> c { c := sub(a, b) }
            r := tstore(x, 2)
        }
    }

    function copyNames(uint256 x) external returns (uint256 r, uint256 s) {
        assembly {
            function mcopy(d, v, n) { sstore(d, add(v, n)) }
            mcopy(stored.slot, x, 32)
        }
        r = stored;
        assembly {
            function mcopy(t) -> u { u := add(t, 9) }
            s := mcopy(x)
        }
    }

    function echo(uint256 v) internal pure returns (uint256 r) {
        assembly {
            function mcopy(t) -> u { u := xor(t, 6) }
            r := mcopy(v)
        }
    }

    // `echo` writes no memory, whatever its Yul function is called.
    function besideMemoryRead(uint256 x) external pure returns (uint256) {
        Pair memory p = Pair(x, 5);
        unchecked {
            return p.a * 3 + echo(x);
        }
    }

    function blobNames(uint256 x) external pure returns (uint256 r, uint256 s) {
        assembly {
            function blobhash(i) -> h { h := add(i, 7) }
            function blobbasefee() -> f { f := 11 }
            function clz(t) -> u { u := add(t, 1) }
            r := blobhash(x)
            s := add(blobbasefee(), clz(x))
        }
    }
}
