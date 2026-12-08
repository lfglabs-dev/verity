// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

contract NestedMemoryArrayFixture {
    uint256 constant Q = 8380417;

    function _addPoly(uint256[] memory a, uint256[] memory b) internal pure returns (uint256[] memory c) {
        c = new uint256[](a.length);
        for (uint256 i = 0; i < a.length; i++) {
            c[i] = addmod(a[i], b[i], Q);
        }
    }

    function addVec(uint256[][] memory a, uint256[][] memory b) external pure returns (uint256[][] memory c) {
        c = new uint256[][](a.length);
        for (uint256 i = 0; i < a.length; i++) {
            c[i] = _addPoly(a[i], b[i]);
        }
    }

    function echoU256(uint256[][] memory a) external pure returns (uint256[][] memory) {
        return a;
    }

    function mutateFirst(uint256[][] memory a) external pure returns (uint256[][] memory) {
        if (a.length > 0 && a[0].length > 0) {
            a[0][0] = 999;
        }
        return a;
    }

    function _touchVoid(uint256[][] memory v) internal pure {
        if (v.length == 0) {
            return;
        }
        v[0][0] = v[0][0];
    }

    function _buildNamed(uint256 n) internal pure returns (uint256[][] memory out) {
        if (n == 0) {
            _touchVoid(out);
            return out;
        }
        out = new uint256[][](n);
        for (uint256 i = 0; i < n; i++) {
            uint256[] memory row = new uint256[](i + 1);
            for (uint256 j = 0; j < i + 1; j++) {
                row[j] = i * 10 + j + 1;
            }
            out[i] = row;
        }
        _touchVoid(out);
    }

    function helperNamedReturn(uint256 n) external pure returns (uint256[][] memory) {
        return _buildNamed(n);
    }

    function _pickUnnamed(uint256[][] memory a, uint256[][] memory b, bool pickFirst)
        internal
        pure
        returns (uint256[][] memory)
    {
        if (pickFirst) {
            return a;
        }
        return b;
    }

    function helperUnnamedBranch(uint256[][] memory a, uint256[][] memory b, bool pickFirst)
        external
        pure
        returns (uint256[][] memory)
    {
        return _pickUnnamed(a, b, pickFirst);
    }

    function _passThrough(uint256[][] memory a) internal pure returns (uint256[][] memory) {
        return a;
    }

    function helperAliasCheck(uint256[][] memory a) external pure returns (uint256, uint256) {
        uint256[][] memory r = _passThrough(a);
        if (r.length > 0 && r[0].length > 0) {
            r[0][0] = r[0][0] + 77;
            return (a[0][0], r[0][0]);
        }
        return (a.length, r.length);
    }

    function _multiNamed(uint256 n, uint256 base)
        internal
        pure
        returns (uint256[][] memory v, uint256 total)
    {
        v = new uint256[][](n);
        for (uint256 i = 0; i < n; i++) {
            uint256[] memory row = new uint256[](2);
            row[0] = base + i;
            row[1] = base + i + 100;
            v[i] = row;
            total += row[0] + row[1];
        }
    }

    function _multiUnnamed(uint256[][] memory a, uint256 k)
        internal
        pure
        returns (uint256[][] memory, uint256)
    {
        if (k == 0) {
            uint256[][] memory empty;
            return (empty, 0);
        }
        return (a, a.length + k);
    }

    function helperMultiReturn(uint256 n, uint256 base) external pure returns (uint256[][] memory) {
        (uint256[][] memory v, uint256 total) = _multiNamed(n, base);
        (uint256[][] memory w, uint256 tag) = _multiUnnamed(v, total);
        if (w.length > 0 && w[0].length > 0) {
            w[0][0] = tag;
        }
        return w;
    }

    function aliasedRowsReturn(uint256 x, uint256 y) external pure returns (uint256[][] memory out) {
        uint256[] memory row = new uint256[](2);
        row[0] = x;
        row[1] = y;
        out = new uint256[][](2);
        out[0] = row;
        out[1] = row;
        row[0] = x + 1;
    }

    function defaultNamedReturn() external pure returns (uint256[][] memory out) {
    }

    function echoU8(uint8[][] memory a) external pure returns (uint8[][] memory) {
        return a;
    }

    function echoBool(bool[][] memory a) external pure returns (bool[][] memory) {
        return a;
    }

    function echoInt16(int16[][] memory a) external pure returns (int16[][] memory) {
        return a;
    }

    function echoBytes4(bytes4[][] memory a) external pure returns (bytes4[][] memory) {
        return a;
    }

    function oobRead(uint256[][] memory a, uint256 i, uint256 j) external pure returns (uint256) {
        return a[i][j];
    }
}
