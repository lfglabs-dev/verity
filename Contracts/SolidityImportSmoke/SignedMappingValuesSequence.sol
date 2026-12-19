// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// Narrow and full-width signed scalar mapping values (1- and 2-key): public getters,
// sign-extended reads (ignoring dirty upper slot bits), default unset zero, masked writes
// and delete (preserving dirty upper slot bits), compound += / -= / *=, prefix and postfix
// ++ / -- (checked Panic(0x11) and unchecked wrapping), storage pointer alias to an inner
// mapping, narrow signed UDVT leaf, and rollback of both storage and events on require.
contract SequenceFixture {
    type SignedDelta is int24;
    mapping(uint8 => int8) public tinySigned;
    mapping(uint24 => int24) public mediumSigned;
    mapping(int16 => int128) public halfSigned;
    mapping(uint256 => int248) public wideSigned;
    mapping(uint256 => int256) public fullSigned;
    mapping(uint8 => mapping(int16 => int128)) public nestedSigned;
    mapping(uint256 => int16) private hiddenSigned;
    mapping(uint256 => SignedDelta) private deltaSigned;
    event SignedUpdated(uint256 indexed key, int24 medium, int8 tiny);

    function storeAndReadSigned(mapping(uint256 => int16) storage m, uint256 k, int16 v) internal returns (int16) {
        m[k] = v;
        m[k] *= int16(1);
        return m[k];
    }

    function change(uint256 x) external returns (int256) {
        uint256 mode = x % 8;
        uint8 k8 = uint8(((x >> 3) % 4) + 1);
        int16 k16 = int16(int256((x >> 5) % 5) - 2);
        uint24 k24 = uint24(((x >> 8) % 4) + 5);
        int256 acc = 0;
        if (mode == 0) {
            int8 v8 = int8(int256((x >> 16) & 0xff));
            int24 v24 = int24(int256((x >> 24) & 0xffffff));
            tinySigned[k8] = v8;
            mediumSigned[k24] = v24;
            halfSigned[k16] = ((x >> 48) & 1) == 1 ? type(int128).min : int128(v24) - 500;
            wideSigned[9] = ((x >> 49) & 1) == 1 ? type(int248).min : int248(-1);
            fullSigned[1] = ((x >> 50) & 1) == 1 ? type(int256).min : int256(v8) - 10;
            nestedSigned[k8][k16] = ((x >> 51) & 1) == 1 ? int128(-1) : int128(v8);
            if (tinySigned[k8] < 0) {
                acc += 1;
            }
            if (tinySigned[k8] == -1) {
                acc += 10;
            }
            if (tinySigned[99] == 0) {
                acc += 100;
            }
            int8 nextTiny = v8 == type(int8).max ? v8 : tinySigned[k8] + 1;
            acc += int256(tinySigned[k8]) + int256(nextTiny) + int256(mediumSigned[k24]);
            int8 rawTiny = tinySigned[k8];
            uint256 rawTinyWord;
            assembly { rawTinyWord := rawTiny }
            if (rawTinyWord == type(uint256).max) {
                acc += 13;
            }
            emit SignedUpdated(k24, v24, v8);
        } else if (mode == 1) {
            int8 delta8 = int8(int256((x >> 16) & 0xff));
            int24 delta24 = int24(int256((x >> 24) & 0x1ff) - 256);
            tinySigned[k8] += delta8;
            mediumSigned[k24] -= delta24;
            nestedSigned[k8][k16] += delta8;
            acc = int256(tinySigned[k8]) + int256(mediumSigned[k24]) + int256(nestedSigned[k8][k16]);
        } else if (mode == 2) {
            int8 factor = int8(int256((x >> 16) & 0xff));
            if (((x >> 24) & 1) == 1) {
                wideSigned[9] = type(int248).min;
                wideSigned[9] *= type(int248).min;
            } else {
                tinySigned[k8] *= factor;
                nestedSigned[k8][k16] *= factor;
            }
            acc = int256(tinySigned[k8]) + int256(nestedSigned[k8][k16]);
        } else if (mode == 3) {
            int8 postOld = tinySigned[k8]++;
            uint256 postRaw;
            assembly { postRaw := postOld }
            if (postRaw == type(uint256).max) {
                acc += 29;
            }
            int24 preNew = --mediumSigned[k24];
            int128 halfOld = halfSigned[k16]--;
            int248 widePre = ++wideSigned[9];
            nestedSigned[k8][k16] -= 1;
            nestedSigned[k8][k16] += 1;
            acc += int256(postOld) * 3 + int256(preNew) * 5 + int256(halfOld) +
                int256(widePre) + int256(nestedSigned[k8][k16]);
        } else if (mode == 4) {
            int8 step = int8(int256((x >> 16) & 0xff));
            unchecked {
                if (((x >> 24) & 1) == 1) {
                    tinySigned[k8] = type(int8).max;
                    int256 wrapInc = int256(++tinySigned[k8]);
                    int256 wrapDec = int256(--tinySigned[k8]);
                    tinySigned[k8] = type(int8).min;
                    tinySigned[k8] *= int8(-1);
                    acc = wrapInc * 11 + wrapDec + int256(tinySigned[k8]);
                } else {
                    tinySigned[k8] += step;
                    tinySigned[k8] -= int8(1);
                    tinySigned[k8] *= int8(2);
                    int256 postVal = int256(tinySigned[k8]++);
                    int256 preVal = int256(--tinySigned[k8]);
                    nestedSigned[k8][k16] *= int128(-3);
                    acc = postVal * 7 + preVal + int256(nestedSigned[k8][k16]);
                }
            }
        } else if (mode == 5) {
            delete tinySigned[k8];
            delete mediumSigned[k24];
            delete wideSigned[9];
            delete nestedSigned[k8][k16];
            acc = int256(tinySigned[k8]) + int256(mediumSigned[k24]) + int256(nestedSigned[k8][k16]);
        } else if (mode == 6) {
            mapping(int16 => int128) storage row = nestedSigned[k8];
            int16 raw16 = int16(int256((x >> 16) & 0xffff));
            row[k16] = int128(raw16);
            int128 beforeInc = row[k16];
            row[k16] += 1;
            int16 viaRef = storeAndReadSigned(hiddenSigned, 1, raw16);
            deltaSigned[1] = SignedDelta.wrap(int24(raw16));
            fullSigned[1] = -7;
            fullSigned[1] *= -3;
            acc = int256(beforeInc) + int256(row[k16]) + int256(viaRef) +
                int256(SignedDelta.unwrap(deltaSigned[1])) + fullSigned[1];
        } else {
            acc = int256(tinySigned[1]) * 17 + int256(mediumSigned[5]) +
                int256(mediumSigned[6]) + int256(halfSigned[-7]) + int256(nestedSigned[1][-2]);
            if (mediumSigned[6] < 0) {
                acc += 1000;
            }
        }
        return acc;
    }

    function fail() external {
        tinySigned[1] = 42;
        mediumSigned[5] = 7;
        nestedSigned[1][-2] = 9;
        emit SignedUpdated(1, 7, 42);
        require(tinySigned[1] < 0, "rollback signed mapping");
    }

    function read() external view returns (int256, int256, int256, int256, int256) {
        return (int256(tinySigned[1]), int256(mediumSigned[5]), int256(wideSigned[9]),
            int256(nestedSigned[1][-2]), int256(hiddenSigned[1]));
    }
}
