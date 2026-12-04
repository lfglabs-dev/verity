// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Stateful differential fixture for statically bounded, non-bumping inline-assembly
// scratch write + keccak256 blocks (`let m := mload(0x40)` without modifying `0x40`).
// change(x) selects a case by c = x % 7 with n = x / 7:
//   0: 5-word write + keccak256(m, 0xa0) including chainid() and address()
//   1: multi-return (string memory, string memory) helper before 5-word scratch keccak
//   2: unaligned overlapping writes + chained inner keccak256 + outer keccak256
//   3: switch with default writing every arm before keccak256(m, 0x40)
//   4: constant stride + empty keccak256(m, 0) + 3-word keccak256(m, 0x60)
//   5: scratch write+keccak followed by high-level abi.encode + new bytes allocation
//   6: live high-level bytes/string buffers allocated BEFORE scratch write+keccak and read AFTER
contract SequenceFixture {
    error ZeroSeed();

    uint256 internal constant WORD_STRIDE = 0x20;
    uint256 internal constant TWO_WORDS = 0x40;

    uint256 internal counter;
    bytes32 internal lastDigest;
    bytes32 internal auxDigest;

    function _pairLabels(uint256 n) internal pure returns (string memory a, string memory b) {
        if (n % 2 == 0) {
            a = "ShortLabel";
            b = "1";
        } else {
            a = "A synthetic label that spans more than one 32-byte memory word";
            b = "2";
        }
    }

    function change(uint256 x) external {
        uint256 c = x % 7;
        uint256 n = x / 7;
        bytes32 tag = bytes32(uint256(0x55aa0000) + n);
        bytes32 prev = lastDigest;
        bytes32 out;
        if (c == 0) {
            assembly {
                let m := mload(0x40)
                mstore(m, tag)
                mstore(add(m, 0x20), prev)
                mstore(add(m, 0x40), n)
                mstore(add(m, 0x60), chainid())
                mstore(add(m, 0x80), address())
                out := keccak256(m, 0xa0)
            }
        } else if (c == 1) {
            (string memory s1, string memory s2) = _pairLabels(n);
            bytes32 h1 = keccak256(bytes(s1));
            bytes32 h2 = keccak256(bytes(s2));
            assembly {
                let m := mload(0x40)
                mstore(m, tag)
                mstore(add(m, 0x20), h1)
                mstore(add(m, 0x40), h2)
                mstore(add(m, 0x60), chainid())
                mstore(add(m, 0x80), address())
                out := keccak256(m, 0xa0)
            }
            auxDigest = h1;
        } else if (c == 2) {
            bytes32 rhs = bytes32(n ^ 0xdeadbeef);
            assembly {
                let m := mload(0x40)
                mstore(m, tag)
                mstore(add(16, m), prev)
                mstore(add(m, 48), rhs)
                let mid := keccak256(add(m, 16), 64)
                mstore(add(add(m, 48), 32), mid)
                out := keccak256(m, 112)
            }
        } else if (c == 3) {
            uint256 sel = n % 3;
            assembly {
                let m := mload(0x40)
                mstore(m, tag)
                switch sel
                case 0 { mstore(add(m, 0x20), prev) }
                case 1 { mstore(add(m, 0x20), n) }
                default { mstore(add(m, 0x20), xor(prev, n)) }
                out := keccak256(m, 0x40)
            }
        } else if (c == 4) {
            assembly {
                let m := mload(0x40)
                mstore(m, tag)
                mstore(add(m, WORD_STRIDE), prev)
                let emptyHash := keccak256(m, 0)
                mstore(add(m, TWO_WORDS), emptyHash)
                out := keccak256(m, 0x60)
            }
        } else if (c == 5) {
            bytes32 inner;
            assembly {
                let m := mload(0x40)
                mstore(m, tag)
                mstore(add(m, 0x20), prev)
                mstore(add(m, 0x40), xor(tag, prev))
                inner := keccak256(m, 0x60)
            }
            bytes memory fresh = new bytes((n % 5) * 8);
            if (fresh.length > 0) {
                fresh[0] = bytes1(uint8(n % 256));
                fresh[fresh.length - 1] = bytes1(0x7f);
            }
            out = keccak256(abi.encode(inner, fresh));
            auxDigest = inner;
        } else {
            uint256 liveLen = (n % 5) * 8 + 8;
            bytes memory liveBuf = new bytes(liveLen + 0);
            liveBuf[0] = bytes1(uint8((n + 3) % 256));
            liveBuf[liveLen - 1] = bytes1(0x5a);
            (string memory s1, string memory s2) = _pairLabels(n);
            bytes32 scratchHash;
            assembly {
                let m := mload(0x40)
                mstore(m, tag)
                mstore(add(m, 0x20), prev)
                mstore(add(m, 0x40), n)
                mstore(add(m, 0x60), chainid())
                mstore(add(m, 0x80), address())
                scratchHash := keccak256(m, 0xa0)
            }
            bytes32 liveBufHash = keccak256(liveBuf);
            bytes32 s1Hash = keccak256(bytes(s1));
            bytes32 s2Hash = keccak256(bytes(s2));
            out = keccak256(abi.encode(scratchHash, liveBufHash, s1Hash, s2Hash));
            auxDigest = scratchHash;
        }
        counter = counter + 1;
        lastDigest = out;
    }

    function fail() external pure {
        revert ZeroSeed();
    }

    function read() external view returns (uint256, bytes32, bytes32) {
        return (counter, lastDigest, auxDigest);
    }
}
