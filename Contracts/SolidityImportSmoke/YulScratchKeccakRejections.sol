// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Located rejection controls for non-bumping inline-assembly scratch write + keccak256.
contract YulScratchKeccakRejections {
    function unwrittenGap(bytes32 a, bytes32 b) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            mstore(add(m, 0x40), b)
            digest := keccak256(m, 0x60)
        }
    }

    function unwrittenTail(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            digest := keccak256(m, 33)
        }
    }

    function zeroInitAssumed() external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            digest := keccak256(m, 0x20)
        }
    }

    function ifBranchOnly(bool cond, bytes32 a, bytes32 b) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            if cond {
                mstore(add(m, 0x20), b)
            }
            digest := keccak256(m, 0x40)
        }
    }

    function switchNoDefault(uint256 sel, bytes32 a, bytes32 b) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            switch sel
            case 0 { mstore(add(m, 0x20), b) }
            case 1 { mstore(add(m, 0x20), a) }
            digest := keccak256(m, 0x40)
        }
    }

    function switchMissingArmWrite(uint256 sel, bytes32 a, bytes32 b) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            switch sel
            case 0 { mstore(add(m, 0x20), b) }
            default { mstore(m, b) }
            digest := keccak256(m, 0x40)
        }
    }

    function forLoopBodyOnly(uint256 n, bytes32 a, bytes32 b) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                mstore(add(m, 0x20), b)
            }
            digest := keccak256(m, 0x40)
        }
    }

    function pointerEscapeReturn(bytes32 a) external pure returns (uint256 out) {
        bytes32 digest;
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            digest := keccak256(m, 0x20)
            out := m
        }
        if (digest == bytes32(0)) out = 0;
    }

    function pointerEscapeAlias(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            let p := m
            mstore(p, a)
            digest := keccak256(m, 0x20)
        }
    }

    function pointerEscapeAliasAdd(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            let p := add(m, 0x20)
            mstore(m, a)
            mstore(p, a)
            digest := keccak256(m, 0x40)
        }
    }

    function pointerEscapeStoreValue() external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, m)
            digest := keccak256(m, 0x20)
        }
    }

    function pointerReassign(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            m := add(m, 0x20)
            digest := keccak256(m, 0x20)
        }
    }

    function multipleScratchBases(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m1 := mload(0x40)
            let m2 := mload(0x40)
            mstore(m1, a)
            mstore(m2, a)
            digest := xor(keccak256(m1, 0x20), keccak256(m2, 0x20))
        }
    }

    function dynamicMstoreOffset(uint256 off, bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(add(m, off), a)
            digest := keccak256(m, 0x20)
        }
    }

    function dynamicKeccakLength(uint256 len, bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            digest := keccak256(m, len)
        }
    }

    function outOfBoundsMstore(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            mstore(add(m, 0x1000), a)
            digest := keccak256(m, 0x20)
        }
    }

    function outOfBoundsKeccak(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            digest := keccak256(m, 0x1001)
        }
    }

    function mloadFromScratchBase(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            let v := mload(m)
            mstore(add(m, 0x20), v)
            digest := keccak256(m, 0x40)
        }
    }

    function noKeccakOnBase(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            mstore(0x00, a)
            digest := keccak256(0x00, 0x20)
        }
    }

    function dirtyFreePointerBefore(bytes32 a) external pure returns (bytes32 digest) {
        assembly {
            mstore(0x21, 1)
            let m := mload(0x40)
            mstore(m, a)
            digest := keccak256(m, 0x20)
        }
    }

    function _bumpingArenaHelper(uint256 x) internal pure returns (uint256 y) {
        assembly {
            let p := mload(0x40)
            mstore(0x40, add(p, 0x20))
            mstore(p, x)
            y := mload(p)
        }
    }

    function mixedWithBumpingArena(bytes32 a) external pure returns (bytes32 digest) {
        uint256 y = _bumpingArenaHelper(uint256(a));
        assembly {
            let m := mload(0x40)
            mstore(m, y)
            digest := keccak256(m, 0x20)
        }
    }

    function incompletePackedKeyScratch(address owner, int24 tickLower, bytes32 salt)
        external
        pure
        returns (bytes32 key)
    {
        assembly ("memory-safe") {
            let fmp := mload(0x40)
            mstore(add(fmp, 0x26), salt)
            mstore(add(fmp, 0x03), tickLower)
            mstore(fmp, owner)
            key := keccak256(add(fmp, 0x0c), 0x3a)
            mstore(add(fmp, 0x40), 0)
        }
    }
}
