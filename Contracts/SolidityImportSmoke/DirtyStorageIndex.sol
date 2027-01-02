// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

struct Entry {
    uint256 a;
    uint256 b;
}

/// Storage arrays indexed by narrow values that are clean, in functions whose assembly leaves a
/// narrow local with bits above its type (#3352). via-IR compares an index with the length as it
/// stands; each of these is cleaned, checked or converted before.
contract DirtyStorageIndex {
    uint256[] internal values;
    uint8[] internal small;
    Entry[] internal entries;
    uint256[5] internal five;
    mapping(uint8 => uint256) internal byKey;

    function fill() internal {
        if (values.length != 0) return;
        for (uint8 i = 0; i < 4; i++) {
            values.push(uint256(i) + 3);
            small.push(i + 7);
            entries.push(Entry(i, uint256(i) * 5));
            five[i] = uint256(i) + 11;
            byKey[i] = uint256(i) + 13;
        }
    }

    function dirty(uint256 x) internal pure returns (uint8 v) {
        assembly {
            v := x
        }
    }

    function second(uint8 v) internal pure returns (uint16) {
        return v;
    }

    function at(uint8 i) internal view returns (uint256) {
        return values[i];
    }

    function converted(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint8 v = dirty(x);
        uint256 wide = v;
        a = values[uint256(v)];
        b = entries[wide].b ^ five[uint16(v)];
        c = small[second(v)];
    }

    function computed(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint8 v = dirty(x);
        unchecked {
            a = values[v + 1];
            b = values[v * 3];
        }
        c = values[v % 4] ^ values[v >> 6] ^ entries[v / 64].b;
    }

    function masked(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint8 v;
        uint8 w;
        uint8 z;
        assembly {
            v := and(x, 7)
            w := byte(30, x)
            z := iszero(x)
        }
        values[z] += 1;
        a = values[z];
        b = x & 0xff00 < 0x400 ? five[w] : 0;
        c = values[v];
    }

    // The dirty word goes elsewhere.
    function elsewhere(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint8 v = dirty(x);
        uint8[] memory m = new uint8[](1);
        m[0] = v;
        small.push(v);
        a = small[small.length - 1] ^ byKey[v];
        b = m[0] < 4 ? values[m[0]] : m[0];
        c = at(uint8(x % 5));
    }
}
