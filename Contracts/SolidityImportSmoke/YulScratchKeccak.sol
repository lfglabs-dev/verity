// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Construct-generic fixture for statically bounded, non-bumping inline-assembly
/// scratch write + keccak256 blocks (`let m := mload(0x40)` without modifying `0x40`).
contract YulScratchKeccakFixture {
    uint256 internal constant WORD_STRIDE = 0x20;
    uint256 internal constant TWO_WORDS = 0x40;

    function _labelPair(bool longForm) internal pure returns (string memory, string memory) {
        if (longForm) {
            return ("Longer-Than-One-Word-Synthetic-Label-Value-1234567890", "v2");
        }
        return ("Alpha", "v1");
    }

    function hashFiveWords(bytes32 tag, bytes32 a, bytes32 b) external view returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, tag)
            mstore(add(m, 0x20), a)
            mstore(add(m, 0x40), b)
            mstore(add(m, 0x60), chainid())
            mstore(add(m, 0x80), address())
            digest := keccak256(m, 0xa0)
        }
    }

    function hashAfterMultiReturnStrings(bytes32 tag, bool longForm) external view returns (bytes32 digest) {
        (string memory first, string memory second) = _labelPair(longForm);
        bytes32 h1 = keccak256(bytes(first));
        bytes32 h2 = keccak256(bytes(second));
        assembly {
            let m := mload(0x40)
            mstore(m, tag)
            mstore(add(m, 0x20), h1)
            mstore(add(m, 0x40), h2)
            mstore(add(m, 0x60), chainid())
            mstore(add(m, 0x80), address())
            digest := keccak256(m, 0xa0)
        }
    }

    function hashUnalignedAndChained(bytes32 a, bytes32 b, bytes32 c) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            mstore(add(16, m), b)
            mstore(add(m, 48), c)
            let mid := keccak256(add(m, 16), 64)
            mstore(add(add(m, 48), 32), mid)
            digest := keccak256(m, 112)
        }
    }

    function hashSwitchAllPaths(uint256 sel, bytes32 a, bytes32 b, bytes32 c)
        external
        pure
        returns (bytes32 digest)
    {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            switch sel
            case 0 {
                mstore(add(m, 0x20), b)
            }
            case 1 {
                mstore(add(m, 0x20), c)
            }
            default {
                mstore(add(m, 0x20), xor(b, c))
            }
            digest := keccak256(m, 0x40)
        }
    }

    function hashConstantStrideAndEmpty(bytes32 a, bytes32 b) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            mstore(add(m, WORD_STRIDE), b)
            let emptyHash := keccak256(m, 0)
            mstore(add(m, TWO_WORDS), emptyHash)
            digest := keccak256(m, 0x60)
        }
    }

    function hashThenHighLevelAlloc(bytes32 a, bytes32 b, bytes memory tail)
        external
        pure
        returns (bytes32 digest)
    {
        bytes32 inner;
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            mstore(add(m, 0x20), b)
            mstore(add(m, 0x40), xor(a, b))
            inner := keccak256(m, 0x60)
        }
        bytes memory encoded = abi.encode(inner, tail);
        digest = keccak256(encoded);
    }

    function hashPreservingLiveBuffer(bytes32 tag, uint256 len, bool longForm)
        external
        view
        returns (bytes32 digest)
    {
        uint256 boundedLen = (len % 5) * 8 + 8;
        bytes memory liveBuf = new bytes(boundedLen + 0);
        liveBuf[0] = bytes1(uint8(len % 256));
        liveBuf[boundedLen - 1] = bytes1(0x5a);
        (string memory first, string memory second) = _labelPair(longForm);
        bytes32 scratchHash;
        assembly {
            let m := mload(0x40)
            mstore(m, tag)
            mstore(add(m, 0x20), len)
            mstore(add(m, 0x40), chainid())
            mstore(add(m, 0x60), address())
            scratchHash := keccak256(m, 0x80)
        }
        bytes32 liveBufHash = keccak256(liveBuf);
        bytes32 firstHash = keccak256(bytes(first));
        bytes32 secondHash = keccak256(bytes(second));
        digest = keccak256(abi.encode(scratchHash, liveBufHash, firstHash, secondHash));
    }
}
