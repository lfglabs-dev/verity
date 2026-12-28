// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Bounded Yul `mload` over `bytes memory` buffers (via-IR and legacy).
contract YulByteBufferLoad {
    function _checkedMul(uint256 a, uint256 b) internal pure returns (uint256) {
        if (a == 0) return 0;
        uint256 c = a * b;
        require(c / a == b);
        return c;
    }
    function _split(bytes memory buf, uint256 idx) internal pure returns (uint256 r, uint256 s, uint8 v1, uint8 v2, uint8 v3) {
        assembly {
            let p := mul(0x41, idx)
            r := mload(add(buf, add(p, 0x20)))
            s := mload(add(buf, add(p, 0x40)))
            v1 := and(mload(add(buf, add(p, 0x41))), 0xff)
            v2 := byte(0, mload(add(buf, add(p, 0x60))))
            v3 := shr(0xf8, mload(add(buf, add(p, 0x60))))
        }
    }
    function decodeLoop(bytes memory buf, bytes memory next, uint256 count) external pure returns (uint256 accR, uint256 accS, uint256 accV, uint256 lenSum) {
        require(buf.length >= _checkedMul(count, 65));
        bytes memory aliased = buf;
        for (uint256 i = 0; i < count; i++) {
            (uint256 r, uint256 s, uint8 v1, uint8 v2, uint8 v3) = _split(aliased, i);
            accR ^= r; accS ^= s;
            accV = (accV << 8) ^ (uint256(v1) | (uint256(v2) << 8) | (uint256(v3) << 16));
        }
        assembly { lenSum := add(mload(buf), mload(next)) }
    }
    function readWindow(bytes memory a, bytes memory b, uint256 off) external pure returns (bytes32 w1, bytes32 w2, uint256 bLen) {
        require(off + 32 <= a.length);
        bytes memory aliasA = a;
        assembly { w1 := mload(add(add(aliasA, off), 0x20)) w2 := mload(add(add(off, 0x20), a)) bLen := mload(b) }
    }
    function readCommuted(bytes memory buf, uint256 rawOff) external pure returns (bytes32 w1, bytes32 w2) {
        require(rawOff >= 32 && rawOff <= buf.length);
        assembly { w1 := mload(add(rawOff, buf)) w2 := mload(add(buf, rawOff)) }
    }
    function readHeadAndByte(bytes memory buf, bytes memory next, uint256 idx) external pure returns (bytes32 head, uint8 bAt, uint256 nextLen) {
        require(idx < buf.length);
        assembly { head := mload(add(buf, 0x20)) bAt := byte(0, mload(add(buf, add(idx, 0x20)))) nextLen := mload(next) }
    }
    function readDerived(uint256 x, uint256 y, uint256 off, uint8 patch) external pure returns (bytes32 wEnc, bytes32 wShift, uint256 bSum) {
        bytes memory enc = abi.encode(x, y);
        require(off <= enc.length - 32);
        bytes memory scratch = new bytes(33 + 32);
        scratch[1] = bytes1(patch); scratch[32] = bytes1(uint8(x));
        bytes memory packed = abi.encodePacked(x, patch, y);
        assembly {
            wEnc := xor(mload(add(enc, add(off, 0x20))), mload(add(scratch, 0x21)))
            wShift := shr(0xf0, mload(add(packed, 0x3f)))
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } { bSum := add(bSum, byte(0, mload(add(enc, add(i, 0x20))))) }
        }
    }
}
