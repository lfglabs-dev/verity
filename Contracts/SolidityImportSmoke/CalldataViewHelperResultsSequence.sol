// SPDX-License-Identifier: MIT
pragma solidity >=0.8.28;

/// Private helpers returning several `bytes calldata` views set by inline assembly, mixed with
/// scalars, destructured by the caller (#3106). The assembly writes arbitrary words to each
/// view's `.offset` / `.length` (no bounds check, as solc performs none); the callers read them
/// through `.length` and Yul `.offset` / `.length` only. An unassigned half of a view keeps
/// solc's zero value (`calldatasize()`, 0). `loads` reads `calldataload` at arbitrary words.
contract CalldataViewHelperResultsFixture {
    error ViewOutOfRange(uint256 aLength, uint256 bLength);

    function _views(bytes calldata blob, uint256 x, uint256 y)
        private pure returns (bool ok, bytes calldata a, bytes calldata b)
    {
        assembly ("memory-safe") {
            ok := iszero(lt(blob.length, 0x40))
            a.offset := add(blob.offset, x)
            a.length := mul(ok, y)
            b.offset := add(add(blob.offset, x), 0x20)
            b.length := sub(blob.length, y)
        }
    }

    function _mixed(bytes calldata blob, uint256 x)
        private pure returns (uint256 tag, bytes calldata a, bool flag, bytes calldata b)
    {
        assembly {
            tag := add(blob.length, x)
            a.length := not(x)
            flag := gt(x, blob.length)
            b.offset := x
        }
    }

    function _scaled(bytes calldata blob, uint256 k)
        private pure returns (bytes calldata a, uint256 n)
    {
        assembly {
            a.offset := blob.offset
            a.length := k
        }
        n = a.length * 3;
    }

    function _shifted(bytes calldata blob, uint256 k)
        private pure returns (bytes calldata c, uint256 inner)
    {
        (bool ok, bytes calldata a, bytes calldata b) = _views(blob, k, k);
        assembly {
            c.offset := b.offset
            c.length := add(a.length, ok)
        }
        inner = b.length;
    }

    function _at(bytes calldata blob, uint256 x) private pure returns (bytes calldata a, uint256 w) {
        assembly {
            a.offset := add(blob.offset, x)
            w := calldataload(a.offset)
        }
    }

    function lengths(bytes calldata blob, uint256 x, uint256 y)
        external pure returns (bool, uint256, uint256)
    {
        (bool ok, bytes calldata a, bytes calldata b) = _views(blob, x, y);
        return (ok, a.length, b.length);
    }

    function mixed(bytes calldata blob, uint256 x)
        external pure returns (uint256, uint256, bool, uint256, uint256, uint256)
    {
        (uint256 tag, bytes calldata a, bool flag, bytes calldata b) = _mixed(blob, x);
        uint256 ao;
        uint256 bo;
        assembly {
            ao := a.offset
            bo := b.offset
        }
        return (tag, a.length, flag, b.length, ao, bo);
    }

    function scaled(bytes calldata blob, uint256 k) external pure returns (uint256, uint256) {
        (bytes calldata a, uint256 n) = _scaled(blob, k);
        return (a.length, n);
    }

    function shifted(bytes calldata blob, uint256 k)
        external pure returns (uint256, uint256, uint256)
    {
        (bytes calldata c, uint256 inner) = _shifted(blob, k);
        uint256 co;
        assembly {
            co := c.offset
        }
        return (c.length, inner, co);
    }

    function bounded(bytes calldata blob, uint256 x, uint256 y) external pure returns (uint256) {
        (bool ok, bytes calldata a, bytes calldata b) = _views(blob, x, y);
        if (!ok || a.length > blob.length) revert ViewOutOfRange(a.length, b.length);
        return a.length + b.length;
    }

    /// `calldataload` at arbitrary words: below 4 (the selector bytes), past the end of
    /// calldata, near 2^256 where `x + 32` wraps, and at a view's offset (`blob.offset + k`,
    /// which wraps below 4 for `k` near 2^256). With canonical calldata `blob.offset` is 0x84,
    /// so the last literal lands `add(blob.offset, ...)` at offset 1.
    function loads(bytes calldata blob, uint256 x, uint256 k)
        external pure returns (uint256 w0, uint256 w1, uint256 w2, uint256 w3)
    {
        (bytes calldata a, uint256 w) = _at(blob, k);
        assembly {
            w0 := xor(calldataload(x), calldataload(mod(x, 5)))
            w1 := xor(calldataload(add(blob.offset, x)), calldataload(a.offset))
            w2 := add(add(calldataload(0), calldataload(1)), add(calldataload(3), calldataload(0x44)))
            w3 := xor(xor(calldataload(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1), calldataload(add(blob.offset, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7d))), w)
        }
    }

    function rootWords(bytes calldata blob) external pure returns (uint256 o, uint256 l) {
        assembly {
            o := blob.offset
            l := blob.length
        }
    }
}
