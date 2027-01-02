// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// Plain one-key scalar-valued `mapping(K => V) storage` state variables passed to internal library
// and contract helpers: bound `using ... for` receivers, direct `L.f(map, ...)` calls, forwarding,
// `if/else` selection across two mappings, aliasing (`a == b`), shadowing parameter names, signed
// keys (`int16`/`int24`, sign-extended to 256 bits), narrow/bool values, `delete`, and rollback.
library ScalarMapOps {
    function xorAt(mapping(int16 => uint256) storage entries, int16 key, uint256 mask) internal {
        entries[key] ^= mask;
    }

    function forwardXor(mapping(int16 => uint256) storage entries, int16 key, uint256 mask) internal {
        xorAt(entries, key, mask);
    }

    function xorAndRead(
        mapping(int16 => uint256) storage a,
        mapping(int16 => uint256) storage b,
        int16 key,
        uint256 mask
    ) internal returns (uint256) {
        a[key] ^= mask;
        return b[key];
    }

    function addNarrow(mapping(int24 => uint128) storage entries, int24 key, uint128 delta)
        internal returns (uint128)
    {
        entries[key] += delta;
        return entries[key];
    }

    function flipFlag(mapping(bytes32 => bool) storage entries, bytes32 tag) internal returns (bool) {
        bool next = !entries[tag];
        entries[tag] = next;
        return next;
    }

    function clearAt(mapping(int16 => uint256) storage entries, int16 key) internal {
        delete entries[key];
    }
}

contract SequenceFixture {
    using ScalarMapOps for mapping(int16 => uint256);
    using ScalarMapOps for mapping(int24 => uint128);
    using ScalarMapOps for mapping(bytes32 => bool);

    uint256 private neighbor;
    mapping(int16 => uint256) internal first;
    mapping(int16 => uint256) internal second;
    mapping(int24 => uint128) internal narrow;
    mapping(address => uint8) internal counts;
    mapping(bytes32 => bool) internal flags;
    uint256 internal stamp;

    event Changed(uint256 selector, uint256 value);

    function bumpCount(mapping(address => uint8) storage m, address who, uint8 delta)
        internal returns (uint8)
    {
        m[who] += delta;
        return m[who];
    }

    function shadowWrite(mapping(int16 => uint256) storage first, int16 key, uint256 val) internal {
        first[key] = val;
    }

    function noop(mapping(int16 => uint256) storage, uint256 out) internal pure returns (uint256) {
        return out;
    }

    function pick16(uint256 x) internal pure returns (int16) {
        uint256 k = (x / 20) % 8;
        if (k == 0) return -32768;
        if (k == 1) return -257;
        if (k == 2) return -1;
        if (k == 3) return 0;
        if (k == 4) return 1;
        if (k == 5) return 32767;
        if (k == 6) return int16(int256(x | 0x12340000ffff));
        return int16(int256((x << 16) | 0x8000));
    }

    function pick24(uint256 x) internal pure returns (int24) {
        uint256 k = (x / 20) % 5;
        if (k == 0) return -8388608;
        if (k == 1) return -1;
        if (k == 2) return 0;
        if (k == 3) return 8388607;
        return int24(int256(x | 0xab0000ffffff));
    }

    function change(uint256 x) external returns (uint256) {
        uint256 c = x % 10;
        bool other = ((x / 10) % 2) == 1;
        uint256 idx = (x / 20) % 4;
        uint256 v = x / 160;
        uint256 mask = v == 0 ? (uint256(1) << 255) : v;
        int16 k16 = pick16(x);
        if (c == 0) {
            if (other) { second.forwardXor(k16, mask); stamp = second[k16]; }
            else { first.forwardXor(k16, mask); stamp = first[k16]; }
        } else if (c == 1) {
            ScalarMapOps.xorAt(first, k16, mask);
            stamp = first[k16];
        } else if (c == 2) {
            stamp = first.xorAndRead(first, k16, mask);
        } else if (c == 3) {
            stamp = ScalarMapOps.xorAndRead(first, second, k16, mask);
        } else if (c == 4) {
            stamp = narrow.addNarrow(pick24(x), uint128(v + 1));
        } else if (c == 5) {
            stamp = bumpCount(counts, address(uint160(0x1000 + idx)), uint8(v + 1));
        } else if (c == 6) {
            stamp = flags.flipFlag(bytes32(idx)) ? 1 : 0;
        } else if (c == 7) {
            if (other) { second.clearAt(k16); } else { ScalarMapOps.clearAt(first, k16); }
            stamp = first[k16] ^ second[k16];
        } else if (c == 8) {
            shadowWrite(second, k16, mask);
            stamp = second[k16] ^ first[k16];
        } else {
            int8 k8 = other ? int8(-1) : int8(1);
            first.xorAt(k8, mask);
            stamp = noop(first, first[int16(k8)]);
        }
        emit Changed(c, stamp);
        return stamp;
    }

    function fail() external {
        neighbor = 77;
        first.forwardXor(-1, 0xdead);
        second.forwardXor(-32768, 0xbeef);
        narrow.addNarrow(-1, 1);
        bumpCount(counts, address(0x1000), 1);
        flags.flipFlag(bytes32(uint256(1)));
        revert("scalar mapping helper rollback");
    }

    function read() external view returns (uint256) {
        uint256 acc;
        unchecked {
            acc = neighbor * 31 + stamp;
            acc = acc * 31 + first[-32768] + first[-257] * 3 + first[-1] * 5 + first[0] * 7 + first[1] * 11 + first[32767] * 13;
            acc = acc * 31 + second[-32768] + second[-257] * 3 + second[-1] * 5 + second[0] * 7 + second[1] * 11 + second[32767] * 13;
            acc = acc * 31 + narrow[-8388608] + narrow[-1] * 3 + narrow[0] * 5 + narrow[8388607] * 7;
            acc = acc * 31 + counts[address(0x1000)] + counts[address(0x1001)] * 3 + counts[address(0x1002)] * 5 + counts[address(0x1003)] * 7;
            acc = acc * 31 + (flags[bytes32(uint256(0))] ? 1 : 0) + (flags[bytes32(uint256(1))] ? 2 : 0)
                + (flags[bytes32(uint256(2))] ? 4 : 0) + (flags[bytes32(uint256(3))] ? 8 : 0);
        }
        return acc;
    }
}

contract SignedKeyGetterFixture {
    using ScalarMapOps for mapping(int16 => uint256);
    uint256 private neighbor;
    mapping(int16 => uint256) public first;
    mapping(int16 => uint256) public second;

    function update(bool other, int16 key, uint256 mask, bool reject) external returns (uint256) {
        uint256 stored;
        if (other) { second.forwardXor(key, mask); stored = second[key]; }
        else { first.forwardXor(key, mask); stored = first[key]; }
        require(!reject, "rollback");
        return stored;
    }
}
