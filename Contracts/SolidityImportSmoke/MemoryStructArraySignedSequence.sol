// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// `S[] memory` of structs with signed members, admitted with the signed scalar member kinds of
// #3112, compared on solc 0.8.34 and 0.8.38, via-IR and legacy: member writes and reads of
// negative values and both extremes, constructor elements and element-to-element aliases,
// narrowing `int128(int256)` conversions (sign extension of the low half), several signed
// widths beside an unsigned member, zeroed elements, storage struct to element and element to
// storage copies, `delete`, and an element passed to a helper (checked negation).
contract SequenceFixture {
    struct Cell {
        int128 v;
    }

    struct Mixed {
        int8 lo;
        uint16 tag;
        int64 mid;
        int256 wide;
    }

    uint256 private stored;
    int256 private lastSum;
    Cell private kept;

    function change(uint256 x) external {
        stored = x;
    }

    function fail() external pure {
        revert("fail");
    }

    function read() external view returns (uint256, int256, int128) {
        return (stored, lastSum, kept.v);
    }

    // Member writes below and above zero, then reads (Panic(0x11) past the int128 minimum).
    function fillCells(int128 x, uint256 n) external returns (int256 total) {
        Cell[] memory cells = new Cell[](n);
        for (uint256 i = 0; i < n; i++) {
            cells[i].v = x - int128(int256(i));
        }
        for (uint256 i = 0; i < n; i++) {
            total += cells[i].v;
        }
        lastSum = total;
    }

    // A constructor element, then an element assigned from another (the pointer, as solc).
    function aliasCells(int128 x, int128 y) external pure returns (int128, int128) {
        Cell[] memory cells = new Cell[](2);
        cells[0] = Cell(x);
        cells[1] = cells[0];
        cells[1].v = y;
        return (cells[0].v, cells[1].v);
    }

    // The low 128 bits of `w`, sign-extended, stored in and read from an element.
    function narrowCell(int256 w) external pure returns (int128, int256) {
        Cell[] memory cells = new Cell[](1);
        cells[0].v = int128(w);
        return (cells[0].v, int256(cells[0].v) * 2);
    }

    // Signed widths beside an unsigned member; elements past the first stay zeroed.
    function mixed(int8 a8, int64 m64, int256 w256, uint256 n, uint256 i) external pure returns (int256) {
        Mixed[] memory ms = new Mixed[](n);
        if (n > 0) {
            ms[0] = Mixed(a8, uint16(n), m64, w256);
        }
        Mixed memory m = ms[i];
        return int256(m.lo) + int256(m.mid) + m.wide / 2 + int256(uint256(m.tag));
    }

    // Element to storage struct, and storage struct to element.
    function keepCell(int128 x) external {
        Cell[] memory cells = new Cell[](1);
        cells[0].v = x;
        kept = cells[0];
    }

    function loadCell() external view returns (int128) {
        Cell[] memory cells = new Cell[](1);
        cells[0] = kept;
        return cells[0].v;
    }

    function _neg(Cell memory c) internal pure returns (int128) {
        return -c.v;
    }

    // `delete` restores zero; the helper's negation panics at the int128 minimum.
    function negCell(int128 x, bool wipe) external pure returns (int128) {
        Cell[] memory cells = new Cell[](1);
        cells[0] = Cell(x);
        if (wipe) {
            delete cells[0];
        }
        return _neg(cells[0]);
    }
}
