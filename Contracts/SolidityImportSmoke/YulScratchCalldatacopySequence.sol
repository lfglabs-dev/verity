// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Construct-generic fixture for non-bumping Yul scratch `calldatacopy` + `keccak256`.
contract YulScratchCalldatacopyFixture {
    error SampleRevert();
    enum Mode { Zero, One, Two }
    bytes32 internal constant DOMAIN_TAG = 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20;
    uint256 internal constant SCRATCH_OFF = 31;
    uint256 internal counter;
    bytes32 internal lastDigest;

    function hashEnvelope(bytes calldata payload, address account, Mode mode, bytes32 tag, uint8 small, bool flag, uint256 count) external pure returns (bytes32 result) {
        assembly {
            let ptr := mload(64)
            calldatacopy(ptr, payload.offset, payload.length)
            let payloadHash := keccak256(ptr, payload.length)
            mstore(ptr, DOMAIN_TAG) mstore(add(ptr, 32), tag) mstore(add(ptr, 64), account) mstore(add(ptr, 96), mode)
            mstore(add(ptr, 128), small) mstore(add(ptr, 160), flag) mstore(add(ptr, 192), count) mstore(add(ptr, 224), payloadHash)
            mstore(add(ptr, 32), keccak256(ptr, 256)) mstore(ptr, 0xabcdef)
            result := keccak256(add(ptr, 29), 35)
        }
    }

    function hashForwarded(bytes calldata data) external pure returns (uint256, bytes32) { return _relay(data); }
    function _relay(bytes calldata data) internal pure returns (uint256, bytes32) { return _leaf(data); }
    function _leaf(bytes calldata data) private pure returns (uint256, bytes32 result) {
        assembly { let p := mload(64) calldatacopy(p, data.offset, data.length) result := keccak256(p, data.length) }
        return (data.length, result);
    }

    function hashOverlap(bytes calldata payload, bytes32 fill) external pure returns (bytes32 payloadHash, bytes32 windowHash, bytes32 dirtyHash) {
        assembly {
            let ptr := mload(0x40)
            mstore(add(ptr, 32), fill) calldatacopy(add(ptr, SCRATCH_OFF), payload.offset, payload.length)
            payloadHash := keccak256(add(ptr, SCRATCH_OFF), payload.length)
            mstore(add(ptr, 1), payloadHash) windowHash := keccak256(add(ptr, 1), 63)
            mstore(ptr, not(0)) mstore(add(ptr, 32), fill)
            calldatacopy(ptr, payload.offset, payload.length) dirtyHash := keccak256(ptr, 64)
        }
    }

    function hashPatched(bytes calldata payload, bytes32 patch) external pure returns (bytes32 out) {
        assembly { let ptr := mload(0x40) calldatacopy(ptr, payload.offset, payload.length) mstore(add(ptr, 2), patch) mstore8(add(ptr, 1), byte(0, patch)) mstore8(add(ptr, 35), byte(1, patch)) out := keccak256(ptr, payload.length) }
    }

    function hashPairAndBranch(bool take, bytes calldata first, bytes calldata second) external pure returns (bytes32 h1, bytes32 h2, bytes32 hCond) {
        assembly {
            let ptr := mload(0x40)
            calldatacopy(ptr, first.offset, first.length)
            calldatacopy(add(ptr, 16), second.offset, second.length)
            h1 := keccak256(ptr, first.length) h2 := keccak256(add(ptr, 16), second.length)
            if take { calldatacopy(add(ptr, 4), second.offset, second.length) hCond := keccak256(add(ptr, 4), second.length) }
        }
    }

    function hashStringMemSafe(string calldata label, bytes calldata payload, bytes32 tag) external returns (bytes32 out) {
        bytes memory live = new bytes((payload.length % 5) * 8 + 8);
        live[0] = bytes1(uint8(payload.length % 256));
        live[live.length - 1] = bytes1(0x5a);
        bytes32 sHash; bytes32 pHash;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            calldatacopy(ptr, label.offset, label.length) sHash := keccak256(ptr, label.length)
            calldatacopy(add(ptr, 4096), payload.offset, payload.length) pHash := keccak256(add(ptr, 4096), payload.length)
        }
        out = keccak256(abi.encode(tag, sHash, pHash, live));
        counter += 1; lastDigest = out;
    }

    function fail() external pure { revert SampleRevert(); }
    function read() external view returns (uint256, bytes32) { return (counter, lastDigest); }
}
