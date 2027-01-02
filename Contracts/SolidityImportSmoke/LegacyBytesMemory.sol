// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

library LegacyBytesHelpers {
    function byteLength(bytes memory data) internal pure returns (uint256) { return data.length; }
    function nestedLength(bytes memory data) internal pure returns (uint256) { return byteLength(data); }
    function rebindLength(bytes memory first, bytes memory second, bool pickSecond) internal pure returns (uint256) {
        if (pickSecond) { first = second; } return first.length;
    }
    function publicLength(bytes memory data) public pure returns (uint256) { return data.length; }
}

contract LegacyBytesMemory {
    using LegacyBytesHelpers for bytes;
    uint256 private stored;
    event Recorded(uint256 length, uint256 total);
    modifier minLen(uint256 n) { require(n > 0, "empty"); _; }
    modifier bumpAfter() { _; stored += 1; }

    function lengthExt(bytes memory data) external pure returns (uint256) { return data.length; }
    function firstWord(bytes memory data) external pure returns (uint256 word) { assembly { word := mload(add(data, 32)) } }
    // The length word and the payload in one load, and a load past the payload.
    function headerLoads(bytes memory data) external pure returns (uint16 kind, uint256 low, uint256 high, uint256 beyond, bool same) {
        assembly { kind := mload(add(data, 2)) low := mload(add(data, 2)) high := mload(add(data, 31)) beyond := mload(add(data, 65)) }
        same = kind == 0x1146;
    }
    function lengthPub(bytes memory data) public pure returns (uint256) { return data.length; }
    function unusedParam(bytes memory, uint256 x) external pure returns (uint256) { return x + 1; }
    function aliasAndRebind(bytes memory a, bytes memory b, bool pick) external pure returns (uint256, uint256) {
        bytes memory chosen = a; if (pick) { chosen = b; } return (chosen.length, a.length);
    }
    function helperForward(bytes memory a, bytes memory b, bool pick) external pure returns (uint256, uint256, uint256) {
        return (LegacyBytesHelpers.rebindLength(a, b, pick), LegacyBytesHelpers.nestedLength(a) + b.byteLength(), lengthPub(a));
    }
    function twoLengths(bytes memory a, bytes memory b) external pure returns (uint256, uint256) { return (a.length, b.length); }
    function mixed(uint8 tag, bytes memory data, address account, bool flag, bytes32 digest) external pure returns (uint256, uint256, address, bool, bytes32) {
        return (uint256(tag), data.length, account, flag, digest);
    }
    function viewWithStorage(bytes memory data) external view returns (uint256) { return data.length + stored; }
    function recordLen(bytes memory data, bool fail) external returns (uint256) { stored += data.length; emit Recorded(data.length, stored); require(!fail, "fail"); return stored; }
    function guardedLen(bytes memory data) public minLen(data.length) bumpAfter returns (uint256) { stored += data.length; return stored; }
    function callGuardedLen(bytes memory data) external returns (uint256) { return guardedLen(data); }
    function scalar(uint256 x) external pure returns (uint256) { return x + 1; }
}

contract LegacyBytesMemoryRejections {
    bytes private constant CONST_BYTES = hex"0102";
    bytes public storedBytes;
    mapping(bytes => uint256) public byBytes;
    mapping(address => bytes) public toBytes;
    struct WithBytes { uint8 a; bytes payload; } WithBytes public wb;
    event RawBytes(bytes data);
    modifier modBytesMem(bytes memory d) { require(d.length > 0); _; }
    modifier modEmitBytes() { _; emit RawBytes(hex"01"); }

    function _id(bytes memory data) internal pure returns (bytes memory) { return data; }
    function headerNotLast(bytes memory a, bytes memory b) external pure returns (uint256 word) { assembly { word := mload(add(a, 2)) } word += b.length; }
    function indexRead(bytes memory data, uint256 i) external pure returns (bytes32) { return data[i]; }
    function indexWrite(bytes memory data, uint256 i) external pure returns (uint256) { data[i] = 0x01; return data.length; }
    function returnBytes(bytes memory data) external pure returns (bytes memory) { return data; }
    function helperReturnBytes(bytes memory data) external pure returns (uint256) { return _id(data).length; }
    function calldataParam(bytes calldata data) external pure returns (uint256) { return data.length; }
    function unusedCalldataParam(bytes calldata) external pure returns (uint256) { return 1; }
    function stringParam(string memory text) external pure returns (uint256) { string memory s = text; return 0; }
    function unusedStringParam(string memory) external pure returns (uint256) { return 1; }
    function uninitialized() external pure returns (uint256) { bytes memory a; return a.length; }
    function allocateNew(uint256 n) external pure returns (uint256) { bytes memory a = new bytes(n); return a.length; }
    function literalHelper() external pure returns (uint256) { return LegacyBytesHelpers.byteLength("abc"); }
    function hexLiteralHelper() external pure returns (uint256) { return LegacyBytesHelpers.byteLength(hex"0102"); }
    function literalReassign(bytes memory data) external pure returns (uint256) { bytes memory a = data; a = "abc"; return a.length; }
    function tupleSwap(bytes memory a, bytes memory b) external pure returns (uint256, uint256) { bytes memory x = a; bytes memory y = b; (x, y) = (y, x); return (x.length, y.length); }
    function deleteLocal(bytes memory data) external pure returns (uint256) { bytes memory a = data; delete a; return a.length; }
    function storageBytesLen() external view returns (uint256) { return storedBytes.length; }
    function constantBytesLen() external pure returns (uint256) { return CONST_BYTES.length; }
    function mappingKeyRead(bytes memory data) external view returns (uint256) { return byBytes[data]; }
    function abiDecodeCall(bytes memory data) external pure returns (uint256) { return abi.decode(data, (uint256)); }
    function abiEncodeDynamic(bytes memory data) external pure returns (uint256) { return abi.encode(data).length; }
    function castBytes(bytes memory data) external pure returns (uint256) { return bytes(data).length; }
    function linkedLibraryCall(bytes memory data) external pure returns (uint256) { return LegacyBytesHelpers.publicLength(data); }
    function rootParamReassign(bytes memory a, bytes memory b) external pure returns (uint256) { a = b; return a.length; }
    function emitBytes(bytes memory data) external { emit RawBytes(data); }
    function writeStorageBytes(bytes memory data) external { storedBytes = data; }
    function payableBytes(bytes memory data) external payable returns (uint256) { return data.length; }
    function modBytesParam(bytes memory data) external modBytesMem(data) returns (uint256) { return data.length; }
    function modEmitBytesFn() external modEmitBytes {}
    function structBytesField() external view returns (uint256) { return LegacyBytesHelpers.byteLength(wb.payload); }
    function structBytesLen() external view returns (uint256) { return wb.payload.length; }
}
