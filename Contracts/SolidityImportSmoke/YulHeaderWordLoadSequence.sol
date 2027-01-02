// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// `mload(add(p, k))` of a `bytes memory` value with `k` below 32: the low bytes of the length
// word, then the first `k` payload bytes. Assigned to a narrow local, the length stays in the
// upper bits, which Solidity cleans at each use and a second assembly block does not.
contract YulHeaderWordLoadFixture {
    error InvalidKind(bytes given);

    event Kind(uint16 indexed topic, uint16 data);

    uint16 internal low;
    uint16 internal high;
    mapping(uint16 => uint256) internal byKind;
    mapping(uint32 => mapping(uint16 => bytes)) internal options;
    bytes internal blob;
    uint256[3] internal counts;

    function store(bytes calldata value) external {
        blob = value;
    }

    function setOptions(uint32 a, uint16 b, bytes calldata value) external {
        options[a][b] = value;
    }

    function read(uint16 kind) external view returns (uint256, uint256, uint256) {
        return (low, high, byKind[kind]);
    }

    // The bytes read: any length, also past the end of the last memory parameter

    function words(bytes memory p) external pure returns (uint256 a, uint256 b, uint256 c, uint256 d) {
        assembly {
            a := mload(add(p, 1))
            b := mload(add(2, p))
            c := mload(add(p, 16))
            d := mload(add(p, 31))
        }
    }

    function pastTheEnd(uint256 x, bytes memory first, bytes memory p)
        external
        pure
        returns (uint256 a, uint256 b, uint256 c, uint256 d)
    {
        require(x > first.length, "small");
        assembly {
            a := mload(add(p, 33))
            b := mload(add(p, 47))
            c := mload(add(add(p, 1), 1))
            d := mload(add(p, 200))
        }
    }

    function oneByte(bytes memory p) external pure returns (uint256 a, uint256 b, uint256 c, uint256 d) {
        assembly {
            a := byte(31, mload(add(p, 1)))
            b := byte(29, mload(add(p, 2)))
            c := shr(240, mload(add(p, 31)))
            d := shr(8, mload(add(p, 1)))
        }
    }

    function guardedFirst(bytes memory p, bytes memory q) external pure returns (uint256 r, bytes32 h) {
        require(p.length >= 2, "short");
        bytes memory e = abi.encode(q.length, type(uint256).max);
        assembly {
            r := mload(add(p, 2))
        }
        h = keccak256(e);
    }

    function _kind(bytes memory p) internal pure returns (uint16 kind) {
        assembly {
            kind := mload(add(p, 2))
        }
    }

    function _raw(bytes memory p) internal pure returns (uint256 word) {
        assembly {
            word := mload(add(p, 2))
        }
    }

    function fromCalldata(bytes calldata p, uint256 i) external pure returns (uint16, uint256) {
        require(p.length >= 2, "short");
        bytes memory tail = p[i:];
        require(tail.length >= 2 && tail.length < 1000, "short");
        return (_kind(p), _raw(tail));
    }

    function fromStorage() external view returns (uint16, uint256) {
        bytes memory p = blob;
        if (p.length < 2) return (0, p.length);
        return (_kind(p), _raw(p));
    }

    function fromEncodings(uint8 x, uint256 y, bytes memory q) external pure returns (uint256, uint256, uint256, uint256) {
        bytes memory packed = abi.encodePacked(x, uint8(y));
        bytes memory joined = bytes.concat(bytes1(x), q);
        require(joined.length > 1, "short");
        return (_raw(packed), _raw(abi.encode(y)), _raw(joined), _raw(hex"0003ff"));
    }

    // Half of the length word, then half of an encoded word.
    function encodedMiddle(uint256 x) external pure returns (uint256 r) {
        bytes memory encoding = abi.encode(x);
        assembly {
            r := mload(add(encoding, 0x10))
        }
    }

    // Uses of the narrow local

    function compared(bytes memory p) external pure returns (bool, bool, bool, uint256) {
        uint16 kind;
        assembly {
            kind := mload(add(p, 2))
        }
        return (kind == 3, kind < 4, kind != 0x0102, kind >= 3 ? 1 : 2);
    }

    function returned(bytes memory p) external pure returns (uint16 kind, uint256 wide, uint8 narrow, bytes4 fixedBytes) {
        assembly {
            kind := mload(add(p, 2))
        }
        wide = kind;
        narrow = uint8(kind);
        fixedBytes = bytes4(uint32(kind));
    }

    function required(bytes memory p) external pure returns (uint256) {
        uint16 kind;
        assembly {
            kind := mload(add(p, 2))
        }
        require(kind == 3, "kind");
        return p.length;
    }

    function emitted(bytes memory p) external {
        require(p.length >= 2, "short");
        uint16 kind;
        assembly {
            kind := mload(add(p, 2))
        }
        emit Kind(kind, kind);
    }

    function stored(bytes memory p) external {
        require(p.length >= 2, "short");
        uint16 kind;
        assembly {
            kind := mload(add(p, 2))
        }
        low = kind;
        byKind[kind] = byKind[kind] + kind;
    }

    // No guard: what these run before the load writes no memory, in solc or in the model.
    function untouched(bytes calldata c, uint256 x, bytes memory p) external returns (uint256 r, uint256 n) {
        bytes memory q = p;
        low = uint16(x);
        if (c.length > 3) n = uint8(c[3]);
        if (x == 9) revert InvalidKind(abi.encode(x));
        for (uint256 i = 0; i < 2; i++) {
            n += q.length + low;
            r ^= _raw(q) >> i;
        }
    }

    function secondBlock(bytes memory p) external pure returns (uint256 dirty, uint256 clean) {
        uint16 kind;
        assembly {
            kind := mload(add(p, 2))
        }
        assembly {
            dirty := kind
        }
        clean = kind;
    }

    // Each operator leaves its own upper bits for the next assembly block, on each pipeline.
    function negated(bytes memory p) external pure returns (uint256 r) {
        uint16 kind = _kind(p);
        kind = ~kind;
        assembly {
            r := kind
        }
    }

    function shifted(bytes memory p) external pure returns (uint256 r) {
        uint16 kind = _kind(p);
        kind = kind << 1;
        assembly {
            r := kind
        }
    }

    function shiftedRight(bytes memory p) external pure returns (uint256 r) {
        uint16 kind = _kind(p);
        kind = kind >> 3;
        assembly {
            r := kind
        }
    }

    function combined(bytes memory p) external pure returns (uint256 r) {
        uint16 kind = _kind(p);
        kind |= 1;
        assembly {
            r := kind
        }
    }

    function narrowed(bytes memory p) external pure returns (uint256 r) {
        uint8 kind = uint8(_kind(p));
        assembly {
            r := kind
        }
    }

    function widened(bytes memory p) external pure returns (uint256 r) {
        uint32 kind = _kind(p);
        assembly {
            r := kind
        }
    }

    function wrapped(bytes memory p) external pure returns (uint256 r) {
        uint16 kind = _kind(p);
        unchecked {
            kind = kind + 1;
        }
        assembly {
            r := kind
        }
    }

    function added(bytes memory p) external pure returns (uint16 r) {
        r = _kind(p);
        r = r + 1;
    }

    function encoded(bytes memory p) external pure returns (bytes32, bytes32) {
        uint16 kind;
        assembly {
            kind := mload(add(p, 2))
        }
        return (keccak256(abi.encode(kind)), keccak256(abi.encodePacked(kind, kind)));
    }

    function flag(bytes memory p) external pure returns (bool b, uint256 r) {
        assembly {
            b := mload(add(p, 1))
        }
        r = b ? 1 : 2;
    }

    // `bytes4` keeps its value in the upper bits, so here the payload bytes are the dirty ones.
    function leftAligned(bytes memory p) external pure returns (bytes4 b, bool same, uint256 raw) {
        assembly {
            b := mload(add(p, 30))
        }
        same = b == bytes4(0);
        assembly {
            raw := b
        }
    }

    function account(bytes memory p) external pure returns (address a) {
        assembly {
            a := mload(add(p, 20))
        }
    }

    function _assertKind(bytes memory p) internal pure {
        uint16 kind;
        assembly {
            kind := mload(add(p, 2))
        }
        if (kind != 3) revert InvalidKind(p);
    }

    function asserted(bytes memory p) external pure returns (uint256) {
        _assertKind(p);
        return p.length;
    }

    // `counts[kind]` is refused through via-IR, which checks the bounds on the uncleaned word.
    function counted(bytes memory p) external returns (uint256) {
        require(p.length >= 2, "short");
        uint16 kind = _kind(p);
        counts[uint256(kind)] = counts[uint256(kind)] + 5;
        return counts[uint256(kind)];
    }

    function combine(uint32 a, uint16 k, bytes calldata extra) external view returns (bytes memory) {
        bytes memory base = options[a][k];
        if (base.length == 0) return extra;
        if (extra.length == 0) return base;
        if (extra.length >= 2) {
            _assertKind(extra);
            return bytes.concat(base, extra[2:]);
        }
        revert InvalidKind(extra);
    }
}
