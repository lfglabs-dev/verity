// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

struct Entry {
    uint256 a;
    uint256 b;
}

/// The same indexes left dirty (#3352). The legacy pipeline cleans an index before it compares it
/// with the length, as the model does; through via-IR these functions do not import.
contract DirtyStorageIndexLegacy {
    uint256[] internal values;
    uint8[] internal small;
    address[] internal accounts;
    Entry[] internal entries;
    uint256[5] internal five;

    function fill() internal {
        if (values.length > 3) return;
        for (uint8 i = 0; i < 4; i++) {
            values.push(uint256(i) + 3);
            small.push(i + 7);
            accounts.push(address(uint160(i) + 21));
            entries.push(Entry(i, uint256(i) * 5));
            five[i] = uint256(i) + 11;
        }
    }

    function dirty(uint256 x) internal pure returns (uint8 v) {
        assembly {
            v := x
        }
    }

    function at(uint8 i) internal view returns (uint256) {
        return values[i];
    }

    modifier within(uint8 i) {
        require(values[i] != 99);
        _;
    }

    function guarded(uint8 i) internal within(i) returns (uint256) {
        return 7;
    }

    function read(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint8 v;
        assembly {
            v := calldataload(4)
        }
        a = values[v] ^ small[v];
        b = uint160(accounts[v]) ^ entries[v].b;
        c = five[v] + (x & 1);
    }

    function written(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint8 v = dirty(x);
        values[v] = 9;
        values[v] += 5;
        values[v]++;
        a = values[0] ^ (values[1] << 32) ^ (values[2] << 64) ^ (values[3] << 96);
        delete values[v];
        b = values[v];
        five[v] = 8;
        entries[v].a = 6;
        c = entries[v].a ^ five[v];
    }

    function popped(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint8 v = dirty(x);
        values.pop();
        a = values[v];
        b = values.length;
        c = 1;
    }

    function passed(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint8 v = dirty(x);
        uint8 w = v;
        a = values[w] ^ at(v);
        b = guarded(w);
        b ^= values[dirty(x)];
        c = values[x > 5 ? v : w] ^ values[uint8(v)];
    }

    function wider(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        fill();
        uint16 v;
        uint128 w;
        assembly {
            v := x
            w := x
        }
        a = values[v];
        b = values[w];
        c = values[v | 1];
    }
}
