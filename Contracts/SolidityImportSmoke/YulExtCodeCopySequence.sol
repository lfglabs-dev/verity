// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
/// Generic fixture for bounded inline-assembly `extcodecopy` into scratch space below `0x40`.
contract YulExtCodeCopyFixture {
    uint256 internal constant SLICE_LEN = 3;
    mapping(address => uint256) public seen;
    function selfMarkers() external view returns (bool plain, bool memSafe, uint256 prefix) {
        /// @solidity memory-safe-assembly
        assembly { extcodecopy(address(), 0, 0, 3) plain := eq(shr(232, mload(0)), 0xef0100) }
        assembly ("memory-safe") { extcodecopy(address(), 0, 0, 3) memSafe := eq(shr(232, mload(0)), 0xef0100) }
        assembly { extcodecopy(address(), 0, 0, 3) prefix := shr(232, mload(0)) }
    }
    function hasSelfMarker() external view returns (bool matched) {
        assembly { extcodecopy(address(), 0, 0, 3) matched := eq(shr(232, mload(0)), 0xef0100) }
    }
    function copySlices(address target) external view returns (uint256 a0, uint256 a1, uint256 b0, uint256 b1) {
        assembly {
            mstore(0, not(0))
            mstore(0x20, 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee)
            extcodecopy(target, 0, 0, 3) a0 := mload(0) a1 := mload(0x20)
            mstore(0, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
            mstore(0x20, 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb)
            extcodecopy(target, 30, 5, 4) b0 := mload(0) b1 := mload(0x20)
        }
    }
    function copyWideAndMasked(address target) external view returns (uint256 s, uint256 w0, uint256 w1, uint256 m) {
        assembly {
            mstore(0, 0x1111111111111111111111111111111111111111111111111111111111111111)
            extcodecopy(target, 2, 30, 6) s := mload(0)
            extcodecopy(target, 0, 1, 64) w0 := mload(0) w1 := mload(0x20)
        }
        assembly {
            extcodecopy(target, 0, 0, 3) extcodecopy(target, 30, 0, 2)
            let p := and(mload(0), 0xffff000000000000000000000000000000000000000000000000000000000000)
            m := xor(xor(shr(232, mload(0)), shl(240, mload(0))), xor(byte(1, mload(0)), p))
        }
    }
    function copyZeroHugeDirty(uint256 rawTarget) external view returns (uint256 w0, uint256 w1) {
        assembly {
            mstore(0, 0x1234) extcodecopy(rawTarget, 0, 0, 0) w0 := mload(0)
            mstore(0, not(0))
            extcodecopy(rawTarget, 4, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 4)
            extcodecopy(rawTarget, 10, 0, 2) w1 := mload(0)
        }
    }
    function copyPreservesHeap(address first, address second) external view returns (bytes32 h, uint256 w0) {
        bytes memory kept = abi.encodePacked(uint8(0x77), uint256(0x99));
        assembly {
            let fp := mload(0x40)
            extcodecopy(first, 0, 0, 32) mstore(0, not(0))
            extcodecopy(second, 0, 0, 32) w0 := mload(0) mstore(0x40, fp)
        }
        h = keccak256(abi.encodePacked(kept, new bytes(33)));
    }
    function copyDirtyHeap(address target) external view returns (bytes32 h, uint256 w0, uint256 w1) {
        assembly {
            let p := mload(0x40)
            mstore(p, not(0)) mstore(add(p, 0x20), not(0)) mstore(add(p, 0x40), not(0))
            h := keccak256(p, 0x60)
        }
        assembly { extcodecopy(target, 0, 0, 64) w0 := mload(0) w1 := mload(0x20) }
    }
    function recordPrefix(address target) external returns (uint256 next) {
        uint256 prev = seen[target]; uint256 prefix;
        assembly { extcodecopy(target, 0, 0, SLICE_LEN) mcopy(0x20, 0, 3) prefix := shr(232, mload(0x20)) }
        next = prev ^ prefix; seen[target] = next;
    }
    function revertSlice(address target) external view {
        assembly { extcodecopy(target, 0, 0, 3) revert(0, 3) }
    }
}
