// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// `bytes.concat` with calldata slices. solc evaluates the arguments left to right, so the bounds
// of a slice (a revert without data) compete with a `Panic` of another argument by position,
// while a storage `bytes` argument is read, and its invalid header found, only after every
// argument has run. The copy ends in clean padding, whatever follows the slice in calldata.
contract CalldataSliceConcatFixture {
    error TooShort(bytes given);

    bytes internal blob;
    uint256 internal stamp;
    mapping(uint32 => mapping(uint16 => bytes)) internal options;

    // Change / read

    function store(bytes calldata value) external {
        blob = value;
    }

    function corrupt(uint256 header) external {
        assembly {
            sstore(blob.slot, header)
        }
    }

    function setOptions(uint32 a, uint16 b, bytes calldata value) external {
        options[a][b] = value;
    }

    function read() external view returns (uint256) {
        return stamp;
    }

    // Positions

    function last(bytes memory a, bytes calldata b) external pure returns (bytes memory) {
        return bytes.concat(a, b[2:]);
    }

    function first(bytes memory a, bytes calldata b) external pure returns (bytes memory) {
        return bytes.concat(b[2:], a);
    }

    function alone(bytes calldata b, uint256 i) external pure returns (bytes memory) {
        return bytes.concat(b[i:]);
    }

    function several(bytes calldata b, bytes calldata c, uint256 i, uint256 j)
        external
        pure
        returns (bytes memory)
    {
        return bytes.concat(b[:i], hex"5151", c[j:], b[i:j], c);
    }

    function computed(bytes calldata b, uint256 i, uint256 n) external pure returns (bytes memory) {
        return bytes.concat(b[i:i + n], bytes1(0xff), b[n - i:]);
    }

    function nested(bytes calldata b, uint256 i, uint256 j) external pure returns (bytes memory) {
        return bytes.concat(b[1:][i:j], b[i:][1:]);
    }

    function messageTail(uint256 x, bytes calldata b) external pure returns (bytes memory) {
        return bytes.concat(msg.data[4:], b[x:]);
    }

    function messageParts(uint256 x, uint256 y) external pure returns (bytes memory) {
        return bytes.concat(msg.data[:x], hex"00", msg.data[y:]);
    }

    function elements(bytes[] calldata items, uint256 i) external pure returns (bytes memory) {
        return bytes.concat(items[0][i:], items[1], items[i][:i]);
    }

    function _twice(bytes calldata part) internal pure returns (bytes memory) {
        return bytes.concat(part, part[1:]);
    }

    function throughHelper(bytes calldata b, uint256 i) external pure returns (bytes memory) {
        return _twice(b[i:]);
    }

    // Order and kind of failure

    function panicThenSlice(bytes calldata b, uint256 i, uint256 d) external pure returns (bytes memory) {
        return bytes.concat(abi.encodePacked(10 / d), b[i:]);
    }

    function sliceThenPanic(bytes calldata b, uint256 i, uint256 d) external pure returns (bytes memory) {
        return bytes.concat(b[i:], abi.encodePacked(10 / d));
    }

    function storageThenSlice(bytes calldata b, uint256 i) external view returns (bytes memory) {
        return bytes.concat(blob, b[i:]);
    }

    function sliceThenStorage(bytes calldata b, uint256 i, uint256 d) external view returns (bytes memory) {
        return bytes.concat(b[i:], blob, abi.encodePacked(10 / d));
    }

    function _allocate(uint256 n) internal pure returns (bytes memory r) {
        unchecked {
            r = new bytes(n);
        }
    }

    function allocateThenSlice(bytes calldata b, uint256 i, uint256 n) external pure returns (bytes memory) {
        return bytes.concat(_allocate(n), b[i:]);
    }

    function sliceThenAllocate(bytes calldata b, uint256 i, uint256 n) external pure returns (bytes memory) {
        return bytes.concat(b[i:], _allocate(n));
    }

    function _advance() internal returns (bytes memory) {
        stamp = stamp + 1;
        return abi.encodePacked(uint8(stamp));
    }

    // The bound of the second slice sees the write of the argument before it, the first does not.
    function effects(bytes calldata b) external returns (bytes memory r) {
        r = bytes.concat(b[stamp:], _advance(), b[stamp:]);
    }

    // The result in memory

    // `abi.encode` pads the copy: calldata after the slice must not show.
    function padded(bytes calldata b, uint256 i, uint256 j) external pure returns (bytes memory) {
        return abi.encode(bytes.concat(b[i:j]), type(uint256).max);
    }

    function encodedBeside(bytes calldata b, uint256 i, uint256 d) external pure returns (bytes memory) {
        return abi.encode(10 / d, bytes.concat(hex"0102", b[i:]), 20 / (d - 1));
    }

    function keptApart(bytes memory a, bytes calldata b, uint256 i) external pure returns (bytes32, uint256, bytes32, bytes32) {
        bytes memory r = bytes.concat(a, b[i:]);
        bytes memory next = abi.encode(type(uint256).max, i);
        return (keccak256(r), r.length, keccak256(next), keccak256(a));
    }

    function sameAsPacked(bytes memory a, bytes calldata b, uint256 i) external pure returns (bool, bytes32) {
        bytes32 h = keccak256(abi.encodePacked(b[i:], a, b[:i]));
        return (h == keccak256(bytes.concat(b[i:], a, b[:i])), h);
    }

    function named(bytes calldata b, uint256 i) external pure returns (bytes32, uint256) {
        bytes calldata part = b[i:];
        return (keccak256(bytes.concat(part, hex"01")), bytes.concat(b[i:], b[i:]).length);
    }

    function chosen(bytes calldata b, uint256 i) external pure returns (bytes memory) {
        return bytes.concat(bytes4(0x01020304), i > 2 ? b[i:] : b[:i], bytes32(i));
    }

    // The new value is built from the old one before the write.
    function appended(bytes calldata b, uint256 i) external returns (bytes memory) {
        blob = bytes.concat(b[i:], blob);
        return blob;
    }

    function combine(uint32 a, uint16 k, bytes calldata extra) external view returns (bytes memory) {
        bytes memory base = options[a][k];
        if (base.length == 0) return extra;
        if (extra.length == 0) return base;
        if (extra.length >= 2) return bytes.concat(base, extra[2:]);
        revert TooShort(extra);
    }
}
