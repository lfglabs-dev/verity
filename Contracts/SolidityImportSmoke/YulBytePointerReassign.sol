// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
interface IByteSliceOracle { function check(bytes32 tag, bytes memory slice) external view returns (uint256); }
/// Bounded Yul `bytes memory` pointer reassignment (via-IR and legacy).
contract YulBytePointerReassign {
    uint256 private nonce;
    function _checkedAdd(uint256 a, uint256 b) internal pure returns (uint256) { uint256 c = a + b; require(c >= a); return c; }
    function _sliceLenAndHash(bytes memory data, uint256 off) internal pure returns (uint256, bytes32) {
        require(_checkedAdd(off, 32) <= data.length);
        uint256 len; assembly { len := mload(add(add(data, off), 0x20)) }
        require(_checkedAdd(_checkedAdd(off, 32), len) <= data.length);
        assembly { data := add(add(data, off), 0x20) }
        return (data.length, keccak256(data));
    }
    function extractAndCall(address oracle, bytes32 tag, bytes memory buf, uint256 off) external view returns (uint256, uint256, bytes32, uint8, bytes memory) {
        require(_checkedAdd(off, 32) <= buf.length);
        uint256 len; assembly { len := mload(add(add(buf, off), 0x20)) }
        require(_checkedAdd(_checkedAdd(off, 32), len) <= buf.length);
        bytes memory slice; assembly { slice := add(add(buf, off), 0x20) }
        uint256 ans = IByteSliceOracle(oracle).check(tag, slice);
        uint256 subLen; bytes32 w; uint8 b0; assembly { subLen := mload(slice) }
        if (slice.length >= 32) { assembly { w := mload(add(slice, 0x20)) } }
        if (slice.length >= 1) { assembly { b0 := byte(0, mload(add(slice, 0x20))) } require(bytes1(b0) == slice[0]); }
        return (ans, subLen, w, b0, slice);
    }
    function rootAndHelper(bytes memory data, uint256 off) external pure returns (uint256 hLen, bytes32 hHash, uint256 origLen, uint256 newLen, bytes32 newHash) {
        bytes memory orig = data; (hLen, hHash) = _sliceLenAndHash(data, off);
        origLen = data.length; uint256 rawOff = off + 32; require(rawOff <= data.length);
        uint256 len; assembly { len := mload(add(rawOff, data)) } require(rawOff + len <= data.length);
        assembly { data := add(data, rawOff) }
        bytes memory reAlias; assembly { reAlias := data }
        newLen = reAlias.length; newHash = keccak256(reAlias); require(orig.length == origLen);
    }
    function _loopEncHash(bytes memory a, uint256 count) internal pure returns (bytes32) {
        bytes memory loopCur;
        for (uint256 i = 0; i < count; ++i) {
            uint256 o = i * 32;
            if (o + 32 <= a.length) { uint256 l; assembly { l := mload(add(add(a, o), 0x20)) } if (o + 32 + l <= a.length) { assembly { loopCur := add(add(a, o), 0x20) } } }
        }
        bytes memory enc = abi.encode(uint256(32), keccak256(loopCur));
        uint256 eLen; assembly { eLen := mload(add(enc, 0x20)) } require(32 + eLen <= enc.length);
        bytes memory encSlice; assembly { encSlice := add(enc, 0x20) }
        return keccak256(encSlice);
    }
    function branchLoopChain(bytes memory a, bytes memory b, uint256 off, bool take, uint256 count) external pure returns (uint256, bytes32, uint256, bytes32) {
        require(count <= 3);
        bytes memory selected = a; bytes memory saved = selected;
        if (take) {
            require(off + 32 <= b.length); uint256 len; assembly { len := mload(add(0x20, add(off, b))) }
            require(off + 32 + len <= b.length); assembly { selected := add(0x20, add(off, b)) }
            if (selected.length >= 32) {
                uint256 innerLen; assembly { innerLen := mload(add(selected, 0x20)) }
                if (32 + innerLen <= selected.length) { bytes memory inner; assembly { inner := add(selected, 0x20) } selected = inner; }
            }
        } else { selected = b; }
        return (selected.length, keccak256(selected), saved.length, _loopEncHash(a, count));
    }
}
