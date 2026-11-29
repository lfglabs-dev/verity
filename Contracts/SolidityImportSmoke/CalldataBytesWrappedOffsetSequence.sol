// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Calldata `bytes`/`string` values whose pointer passed a signed tail check
// (`bytes[]` elements, calldata struct members): an offset such as 2^255 is
// accepted, leaving a zero length and a data pointer past `calldatasize`.
// via-IR's calldata-to-memory conversion (`keccak256`, memory locals,
// assignments, returns, memory helper arguments, helper returns, hashed
// slices) then reverts on `add(data, len) > calldatasize()`; legacy codegen
// and ABI/packed encoding, storage writes and events do not check.
contract SequenceFixture {
    struct Box {
        uint256 tag;
        bytes payload;
        string label;
    }

    struct Outer {
        uint256 k;
        Box inner;
    }

    event Logged(bytes data);

    uint256 private stored;
    bytes private storedBytes;

    function digest(bytes calldata part) internal pure returns (bytes32) {
        return keccak256(part);
    }

    function size(bytes memory part) internal pure returns (uint256) {
        return part.length + 1;
    }

    function labelSize(string memory part) internal pure returns (uint256) {
        return bytes(part).length + 2;
    }

    function echo(bytes calldata part) internal pure returns (bytes memory) {
        return part;
    }

    function emptySlice(bytes calldata part) internal pure returns (bytes calldata) {
        return part[0:0];
    }

    function two(bytes memory part, uint256 k) internal pure returns (uint256) {
        return part.length + k;
    }

    function relay(bytes calldata part, uint256 j) internal pure returns (uint256) {
        return two(part, 10 / j);
    }

    // `bytes[]` elements.
    function elementHash(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return keccak256(d[i]);
    }

    function elementLocal(bytes[] calldata d, uint256 i) external pure returns (uint256) {
        bytes memory m = d[i];
        return m.length;
    }

    function elementAssign(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        bytes memory m = d[0];
        m = d[i];
        return keccak256(m);
    }

    function elementMemoryArg(bytes[] calldata d, uint256 i) external pure returns (uint256) {
        return size(d[i]);
    }

    function elementCalldataArg(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return digest(d[i]);
    }

    function elementHelperReturn(bytes[] calldata d, uint256 i) external pure returns (uint256) {
        return echo(d[i]).length;
    }

    function elementSliceHash(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return keccak256(d[i][0:0]);
    }

    function elementSliceLocalHash(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        bytes calldata x = d[i][0:0];
        return keccak256(x);
    }

    function elementSliceHelperHash(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return keccak256(emptySlice(d[i]));
    }

    function elementTernaryHash(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return keccak256(i == 7 ? d[0] : d[i]);
    }

    function elementTernaryMemoryArg(bytes[] calldata d, uint256 i) external pure returns (uint256) {
        return size(i == 7 ? d[0] : d[i]);
    }

    function elementSliceMemoryArg(bytes[] calldata d, uint256 i) external pure returns (uint256) {
        return size(d[i][0:0]);
    }

    function elementSliceCalldataArg(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return digest(d[i][0:0]);
    }

    function elementStringArg(bytes[] calldata d, uint256 i) external pure returns (uint256) {
        return labelSize(string(d[i]));
    }

    // A memory-typed conditional converts its calldata branch, even as an encoding operand.
    function elementMixedPacked(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(i == 7 ? bytes("") : d[i]));
    }

    function elementPacked(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(d[i], uint8(1)));
    }

    function elementEncoded(bytes[] calldata d, uint256 i) external pure returns (bytes32) {
        return keccak256(abi.encode(d[i]));
    }

    function elementLength(bytes[] calldata d, uint256 i) external pure returns (uint256) {
        return d[i].length;
    }

    function elementStore(bytes[] calldata d, uint256 i) external {
        storedBytes = d[i];
        stored = storedBytes.length + 7;
    }

    function elementEmit(bytes[] calldata d, uint256 i) external {
        emit Logged(d[i]);
    }

    // solc converts a memory argument after evaluating every argument: a later
    // argument's panic wins over the conversion's revert.
    function orderElement(bytes[] calldata d, uint256 i, uint256 j) external pure returns (uint256) {
        return two(d[i], 10 / j);
    }

    function orderSlice(bytes[] calldata d, uint256 i, uint256 j) external pure returns (uint256) {
        return two(d[i][0:0], 10 / j);
    }

    function orderTernary(bytes[] calldata d, uint256 i, uint256 j) external pure returns (uint256) {
        return two(i == 7 ? d[0] : d[i], 10 / j);
    }

    function orderString(bytes[] calldata d, uint256 i, uint256 j) external pure returns (uint256) {
        return two(bytes(string(d[i])), 10 / j);
    }

    function orderRelay(bytes[] calldata d, uint256 i, uint256 j) external pure returns (uint256) {
        return relay(d[i], j);
    }

    function orderMember(Box calldata b, uint256 j) external pure returns (uint256) {
        return two(b.payload, 10 / j);
    }

    // Calldata struct members.
    function memberHash(Box calldata b) external pure returns (bytes32) {
        return keccak256(b.payload);
    }

    function memberReturn(Box calldata b) external pure returns (bytes memory) {
        return b.payload;
    }

    function memberLocal(Box calldata b) external pure returns (uint256) {
        bytes memory m = b.payload;
        return m.length;
    }

    function memberMemoryArg(Box calldata b) external pure returns (uint256) {
        return size(b.payload);
    }

    function memberCalldataArg(Box calldata b) external pure returns (bytes32) {
        return digest(b.payload);
    }

    function memberPacked(Box calldata b) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(b.payload, b.tag));
    }

    function labelHash(Box calldata b) external pure returns (bytes32) {
        return keccak256(bytes(b.label));
    }

    function labelLocal(Box calldata b) external pure returns (uint256) {
        string memory s = b.label;
        return bytes(s).length;
    }

    function labelMemoryArg(Box calldata b) external pure returns (uint256) {
        return labelSize(b.label);
    }

    function labelBytesArg(Box calldata b) external pure returns (uint256) {
        return size(bytes(b.label));
    }

    function nestedHash(Outer calldata o) external pure returns (bytes32) {
        return keccak256(o.inner.payload);
    }

    // A root `bytes calldata` parameter (unsigned entry checks: never wraps).
    function rootHash(bytes calldata b) external pure returns (bytes32) {
        return keccak256(b);
    }

    function rootReturn(bytes calldata b) external pure returns (bytes memory) {
        return b;
    }

    function change(uint256 x) external {
        stored = x;
    }

    function fail() external pure {
        revert("fail");
    }

    function read() external view returns (uint256) {
        return stored;
    }
}
