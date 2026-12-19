// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;
// Differential fixture for non-bumping Yul scratch-base (`let ptr := mload(0x40)`) call inputs.
contract YulScratchCallInputFixture {
    uint256 internal constant FIVE_WORDS = 0xa0;
    uint256 internal calls; uint256 internal lastAcc;
    function staticFive(address target, bytes32 a, bytes32 b, bytes32 c, uint256 d, uint256 e)
        external view returns (bool ok, uint256 out, bytes32 liveHash) {
        bytes memory live = abi.encode(a, e);
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, a) mstore(add(ptr, 0x20), b) mstore(add(ptr, 0x40), c)
            mstore(add(ptr, 0x60), d) mstore(add(ptr, 0x80), e)
            mstore(0x00, 0)
            ok := staticcall(gas(), target, ptr, FIVE_WORDS, 0x00, 0x20)
            out := mload(0x00)
        }
        bytes memory fresh = abi.encode(d, e);
        liveHash = keccak256(abi.encode(live, fresh));
    }
    function staticSlice(address target, uint256 sel, bytes32 a, bytes32 b)
        external view returns (bool ok, uint256 out, bytes32 digest) {
        assembly {
            let ptr := mload(0x40)
            mstore(0x00, 0)
            switch sel
            case 2 { ok := staticcall(gas(), target, add(ptr, 0x20), 0, 0x00, 0x20) }
            case 3 { ok := staticcall(gas(), target, ptr, 0, 0x00, 0x20) }
            default {
                mstore(ptr, a) mstore(add(0x10, ptr), b)
                switch sel case 0 { mstore(add(ptr, 0x30), xor(a, b)) } default { mstore(add(ptr, 0x30), a) }
                mstore8(add(ptr, 0x50), byte(0, b))
                digest := keccak256(ptr, 0x51)
                ok := staticcall(gas(), target, add(ptr, 0x10), 0x41, 0x00, 0x20)
                if and(iszero(ok), eq(sel, 1)) { revert(ptr, 0x51) }
            }
            out := mload(0x00)
        }
    }
    function callFour(address target, uint256 a, uint256 b, uint256 c, uint256 d)
        external returns (bool ok, uint256 out, bytes32 liveHash) {
        bytes memory live = abi.encode(a, d);
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(0x00, 0)
            if iszero(a) { ok := call(gas(), target, 0, ptr, 0, 0x00, 0x20) }
            if a {
                mstore(ptr, a) mstore(add(ptr, 0x20), b) mstore(add(ptr, 0x40), c) mstore(add(ptr, 0x60), d)
                ok := call(gas(), target, 0, ptr, 0x80, 0x00, 0x20)
            }
            out := mload(0x00)
        }
        liveHash = keccak256(live);
    }
    function delegateFive(bytes4 sel, uint256 a, uint256 b, uint256 c, uint256 d, uint256 e)
        external returns (bool ok, uint256 out) {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(add(ptr, 0x20), sel) mstore(add(ptr, 0x24), a) mstore(add(ptr, 0x44), b)
            mstore(add(ptr, 0x64), c) mstore(add(ptr, 0x84), d) mstore(add(ptr, 0xa4), e)
            mstore(0x00, 0)
            switch a case 0 { ok := delegatecall(gas(), address(), add(ptr, 0x20), 0, 0x00, 0x20) }
            default { ok := delegatecall(gas(), address(), add(ptr, 0x20), 0xa4, 0x00, 0x20) }
            out := mload(0x00)
        }
    }
    function echoFive(bytes32 a, bytes32 b, bytes32 c, uint256 d, uint256 e)
        external view returns (bool ok, bytes32 outHash) {
        bytes memory out = new bytes(160);
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, a) mstore(add(ptr, 0x20), b) mstore(add(ptr, 0x40), c)
            mstore(add(ptr, 0x60), d) mstore(add(ptr, 0x80), e)
            ok := staticcall(gas(), 0x04, ptr, 0xa0, add(out, 0x20), mload(out))
        }
        outHash = keccak256(out);
    }
    function recordFive(uint256 a, uint256 b, uint256 c, uint256 d, uint256 e) external returns (uint256) {
        calls += 1; require(b != 0);
        unchecked { lastAcc = a ^ (b * 3) ^ (c * 5) ^ (d * 7) ^ (e * 11); }
        return lastAcc;
    }
    function read() external view returns (uint256, uint256) { return (calls, lastAcc); }
}
