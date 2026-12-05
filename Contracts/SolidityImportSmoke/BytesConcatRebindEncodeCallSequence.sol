// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Three byte-buffer shapes that the importer admits on purpose, compared on solc 0.8.34 and
// 0.8.38, via-IR and legacy, against models imported with each pipeline:
// - a root `bytes memory` return of `bytes.concat` over fixed-size `bytes32` / `bytes4`
//   words (the unnamed root dynamic bytes return path, #2477), and `bytes.concat` used as a
//   value: converted to `bytes32` and indexed (out-of-range indices revert `Panic(0x32)`);
// - a `(bool, bytes memory)` tuple assignment into a `bytes memory` local initialised with
//   `new bytes(n)` (rebound like `x = <buffer>`, #2985), including the `Panic(0x41)` of the
//   initialiser before the helper call;
// - `abi.encodeCall` with a static scalar struct beside a `bytes` / `string` parameter
//   (static head words inline, then the dynamic tail, #3065), from a literal, a calldata
//   argument and a memory buffer.
struct Pair {
    uint256 a;
    uint256 b;
}

struct Packed {
    uint8 tag;
    address who;
    bool flag;
}

interface ISink {
    function put(Pair calldata p, bytes calldata data) external;
    function label(string calldata s, Packed calldata q) external;
}

contract SequenceFixture {
    error TooShort(uint256 n);

    uint256 private stored;
    bytes32 private lastHash;
    uint256 private lastLen;

    function pair(uint256 x) internal pure returns (bool, bytes memory) {
        if (x == 7) revert TooShort(x);
        return (x > 1, abi.encode(x));
    }

    function packedPair(uint256 x) internal pure returns (bool, bytes memory) {
        return (x % 2 == 0, abi.encodePacked(uint16(x), bytes1(0xab)));
    }

    // Root returns of `bytes.concat` over fixed-size byte words.
    function concatWord(uint256 x) external pure returns (bytes memory) {
        return bytes.concat(bytes32(x));
    }

    function concatWords(uint256 x, bytes32 tag) external pure returns (bytes memory) {
        return bytes.concat(bytes4(tag), bytes32(x), tag);
    }

    // Tuple assignment into a `new bytes(n)` local, as in a reused scratch buffer.
    function rebindNewBytes(uint256 x) external returns (uint256) {
        stored = x;
        bool ok;
        bytes memory r = new bytes(x + 1);
        (ok, r) = pair(x);
        lastHash = keccak256(r);
        lastLen = r.length;
        return ok ? r.length : 0;
    }

    function rebindNewBytesTwice(uint256 x) external returns (bytes32) {
        bool ok;
        bytes memory r = new bytes(x % 70);
        r[0] = bytes1(0xff);
        (ok, r) = packedPair(x);
        bytes32 first = keccak256(r);
        (ok, r) = pair(x / 2);
        lastHash = keccak256(abi.encodePacked(first, r, ok));
        lastLen = r.length;
        return lastHash;
    }

    // `abi.encodeCall` with a static struct beside a dynamic parameter.
    function encodeStructBesideLiteral(uint256 x) external returns (bytes32) {
        stored = x;
        return keccak256(abi.encodeCall(ISink.put, (Pair(x, 1), "ab")));
    }

    function encodeStructBesideCalldata(uint256 x, uint256 y, bytes calldata data)
        external
        returns (bytes32)
    {
        stored = x ^ y;
        lastHash = keccak256(abi.encodeCall(ISink.put, (Pair(x, y), data)));
        return lastHash;
    }

    function encodeStructAfterString(uint8 tag, address who, uint256 n) external pure returns (bytes memory) {
        bytes memory s = new bytes(n % 66);
        if (s.length > 0) s[0] = bytes1(tag);
        return abi.encodeCall(ISink.label, (string(s), Packed(tag, who, n % 3 == 0)));
    }

    // `bytes.concat` used as a value: a `bytes32` conversion and an index (`Panic(0x32)`
    // past the 36-byte buffer).
    function concatHead(uint256 x, bytes32 tag) external pure returns (bytes32) {
        return bytes32(bytes.concat(bytes4(tag), bytes32(x)));
    }

    function concatByteAt(uint256 x, uint256 i) external returns (uint8) {
        uint8 v = uint8(bytes.concat(bytes32(x), bytes4(uint32(x)))[i]);
        stored = v;
        return v;
    }

    function change(uint256 x) external {
        stored = x;
    }

    function fail() external pure {
        revert("fail");
    }

    function read() external view returns (uint256, bytes32, uint256) {
        return (stored, lastHash, lastLen);
    }
}
