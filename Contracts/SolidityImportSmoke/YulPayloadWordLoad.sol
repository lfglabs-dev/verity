// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

struct Pair {
    uint256 a;
    uint256 b;
}

/// Words of a `bytes memory` buffer of 0 to 69 bytes, loaded only when they start inside it, with
/// something else allocated behind the buffer (#3311).
contract YulPayloadWordLoad {
    bytes internal stored;

    event Noted(uint256 a, uint256 b);
    event Filled(
        uint256 a, uint256 b, uint256 c, uint256 d, uint256 e, uint256 f, uint256 g, uint256 h
    );

    // solc encodes an event where the next allocation will be and leaves its bytes there.
    function dirtyMemory() internal {
        uint256 m = type(uint256).max;
        emit Filled(m, m, m, m, m, m, m, m);
    }

    function chained(bytes32 before, uint256 word) internal pure returns (bytes32) {
        return keccak256(abi.encode(before, word));
    }

    function firstWords(bytes memory p) internal pure returns (uint256 a, uint256 b) {
        if (p.length != 0) {
            assembly {
                a := mload(add(p, 0x20))
            }
        }
        if (p.length > 32) {
            assembly {
                b := mload(add(0x40, p))
            }
        }
    }

    // A word that ends with the payload, shifted by `k`; a short payload starts it in the length.
    function lastWord(bytes memory p) internal pure returns (uint256 w) {
        uint256 n = p.length;
        if (n >= 20) {
            assembly {
                w := mload(add(p, sub(n, 20)))
            }
        }
    }

    function copied(bytes calldata data) internal pure returns (bytes memory) {
        return data;
    }

    function encodedBehind(uint256 x) external pure returns (uint256 a, uint256 b, uint256 c) {
        bytes memory p = msg.data[4:4 + x % 33];
        bytes memory e = abi.encode(uint256(7));
        (a, b) = firstWords(p);
        c = lastWord(p) ^ e.length;
    }

    function arrayBehind(uint256 x) external pure returns (uint256 a, uint256 b, uint256 c) {
        bytes memory p = msg.data[4:4 + x % 33];
        uint256[] memory e = new uint256[](3);
        e[0] = type(uint256).max;
        (a, b) = firstWords(p);
        c = lastWord(p) ^ e[0];
    }

    function structBehind(uint256 x) external pure returns (uint256 a, uint256 b, uint256 c) {
        bytes memory p = msg.data[4:4 + x % 33];
        Pair memory e = Pair(type(uint256).max, 8);
        (a, b) = firstWords(p);
        c = lastWord(p) ^ e.a;
    }

    function storageCopy(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        bytes memory d = msg.data[4:4 + x % 33];
        stored = d;
        bytes memory p = stored;
        bytes memory e = stored;
        (a, b) = firstWords(p);
        c = lastWord(p) ^ e.length;
    }

    function fromHelper(uint256 x) external pure returns (uint256 a, uint256 b, uint256 c) {
        bytes memory p = copied(msg.data[4:4 + x % 33]);
        bytes memory e = hex"070809";
        (a, b) = firstWords(p);
        c = lastWord(p) ^ e.length;
    }

    function packed(uint256 x) external pure returns (uint256 a, uint256 b, uint256 c) {
        bytes memory p = abi.encodePacked(uint8(x), msg.data[4:], msg.data[4:4 + x % 33]);
        bytes memory e = abi.encode(x);
        (a, b) = firstWords(p);
        c = lastWord(p) ^ e.length;
    }

    function eventBehind(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        bytes memory p = msg.data[4:4 + x % 33];
        emit Noted(type(uint256).max, 8);
        (a, b) = firstWords(p);
        c = lastWord(p);
    }

    function callData(uint256 x) external pure returns (uint256 a, uint256 b, uint256 c) {
        bytes memory p = msg.data;
        bytes memory e = abi.encode(x);
        (a, b) = firstWords(p);
        c = lastWord(p) ^ e.length;
    }

    function shortString(uint256 n, uint256 word) internal pure returns (string memory) {
        string memory s = new string(32);
        assembly ("memory-safe") {
            mstore(s, n)
            mstore(add(s, 0x20), word)
        }
        return s;
    }

    // The bytes of the word past a short length are not zero.
    function fromShortString(uint256 x) external pure returns (uint256 a, uint256 b) {
        bytes memory p = bytes(shortString(x % 33, ~x));
        bytes memory e = abi.encode(x);
        if (p.length != 0) {
            assembly {
                a := mload(add(p, 0x20))
            }
        }
        b = e.length;
    }

    // The offset and length words of an encoding are there even when its argument is empty.
    function dynamicEncodings(uint256 x) external pure returns (uint256 a, uint256 b, uint256 c) {
        bytes memory data = msg.data[4:4 + x % 33];
        bytes memory p = abi.encode(data);
        bytes memory q = abi.encodeWithSelector(0x01020304, data, x);
        bytes memory e = abi.encode(x);
        assembly {
            a := mload(add(p, 0x20))
            b := xor(mload(add(p, 0x40)), mload(add(q, 0x20)))
            c := xor(mload(add(q, 0x60)), mload(e))
        }
    }

    // Lengths known to the importer need no check.
    function knownLengths(uint256 x) external pure returns (uint256 a, uint256 b, uint256 c) {
        bytes memory p = abi.encodePacked(uint8(x));
        bytes memory q = abi.encodeWithSelector(0x01020304, x);
        bytes memory e = abi.encode(x);
        assembly {
            a := mload(add(p, 0x20))
            b := xor(mload(add(q, 0x20)), shr(224, mload(add(q, 0x40))))
            c := mload(add(e, 0x20))
        }
    }

    // An encoding that starts with a selector ends inside a word that solc does not clear: only
    // its own bytes are read, by assembly and by everything else that takes the buffer.
    function selectorAfterEvent(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        dirtyMemory();
        bytes memory p = abi.encodeWithSelector(0x01020304, x);
        dirtyMemory();
        bytes memory q = abi.encodeWithSignature("f(uint256)", x);
        assembly {
            a := xor(mload(add(p, 0x20)), shr(224, mload(add(p, 0x40))))
            b := byte(3, mload(add(q, 0x40)))
            let cur := add(q, 0x20)
            c := xor(mload(add(cur, 4)), keccak256(add(p, 0x20), mload(p)))
        }
        b ^= lastWord(p) ^ lastWord(q);
    }

    function selectorConsumers(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        dirtyMemory();
        bytes memory p = abi.encodeWithSelector(0x01020304);
        dirtyMemory();
        bytes memory q = abi.encodeWithSelector(0x01020304, x);
        a = uint256(bytes32(p)) ^ uint256(keccak256(abi.encode(p, q)));
        stored = p;
        assembly {
            b := sload(stored.slot)
        }
        stored = q;
        bytes memory copy = new bytes(40);
        assembly {
            mcopy(add(copy, 0x20), add(q, 0x20), 36)
        }
        c = uint256(keccak256(stored)) ^ uint256(keccak256(copy)) ^ uint8(q[35]);
    }

    // Buffers whose last word solc does clear.
    function paddedAfterEvent(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        bytes memory d = msg.data[4:4 + x % 33];
        stored = d;
        dirtyMemory();
        bytes memory p = copied(msg.data[4:4 + x % 33]);
        (a, b) = firstWords(p);
        bytes32 h = chained(bytes32(a), b);
        dirtyMemory();
        p = stored;
        (a, b) = firstWords(p);
        h = chained(chained(h, a), b);
        dirtyMemory();
        p = msg.data;
        (a, b) = firstWords(p);
        h = chained(chained(h, a), b);
        dirtyMemory();
        p = hex"0102030405";
        (a, b) = firstWords(p);
        h = chained(chained(h, a), b);
        bytes memory e = abi.encode(d);
        dirtyMemory();
        bytes memory q = abi.decode(e, (bytes));
        (a, b) = firstWords(q);
        c = uint256(chained(chained(h, a), b));
    }

    function packedAfterEvent(uint256 x) external returns (uint256 a, uint256 b, uint256 c) {
        bytes memory d = msg.data[4:4 + x % 33];
        dirtyMemory();
        bytes memory p = abi.encodePacked(uint8(x), address(uint160(x)));
        (a, b) = firstWords(p);
        bytes32 h = chained(bytes32(a), b);
        dirtyMemory();
        p = abi.encodePacked(x, uint16(x));
        (a, b) = firstWords(p);
        h = chained(chained(h, a), b);
        dirtyMemory();
        p = abi.encodePacked(uint16(x), d);
        (a, b) = firstWords(p);
        h = chained(chained(h, a), b);
        dirtyMemory();
        p = abi.encodePacked(uint8(x), msg.data[4:4 + x % 33]);
        (a, b) = firstWords(p);
        h = chained(chained(h, a), b);
        dirtyMemory();
        p = abi.encodePacked(d, uint8(x));
        (a, b) = firstWords(p);
        h = chained(chained(h, a), b);
        dirtyMemory();
        p = bytes.concat(abi.encodeWithSelector(0x01020304, x));
        (a, b) = firstWords(p);
        c = uint256(chained(chained(h, a), b));
    }
}
