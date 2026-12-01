// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

interface IERC1271 {
    function isValidSignature(bytes32 hash, bytes memory signature) external view returns (bytes4 magicValue);
}

/// OpenZeppelin 5.7 `ECDSA` (calldata path, #2920).
library ECDSA {
    enum RecoverError {
        NoError,
        InvalidSignature,
        InvalidSignatureLength,
        InvalidSignatureS
    }

    function tryRecoverCalldata(
        bytes32 hash,
        bytes calldata signature
    ) internal pure returns (address recovered, RecoverError err, bytes32 errArg) {
        if (signature.length == 65) {
            bytes32 r;
            bytes32 s;
            uint8 v;
            assembly ("memory-safe") {
                r := calldataload(signature.offset)
                s := calldataload(add(signature.offset, 0x20))
                v := byte(0, calldataload(add(signature.offset, 0x40)))
            }
            return tryRecover(hash, v, r, s);
        } else {
            return (address(0), RecoverError.InvalidSignatureLength, bytes32(signature.length));
        }
    }

    function tryRecover(
        bytes32 hash,
        uint8 v,
        bytes32 r,
        bytes32 s
    ) internal pure returns (address recovered, RecoverError err, bytes32 errArg) {
        if (uint256(s) > 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0) {
            return (address(0), RecoverError.InvalidSignatureS, s);
        }

        address signer = ecrecover(hash, v, r, s);
        if (signer == address(0)) {
            return (address(0), RecoverError.InvalidSignature, bytes32(0));
        }

        return (signer, RecoverError.NoError, bytes32(0));
    }
}

/// OpenZeppelin 5.7 `SignatureChecker` calldata path (exact vendored code) plus OZ 5.0-5.5
/// `eq(returndatasize(), 0x20)` / `hex"1626ba7e..."` / `let length := signature.length` variant.
library SignatureChecker {
    function isValidSignatureNowCalldata(
        address signer,
        bytes32 hash,
        bytes calldata signature
    ) internal view returns (bool) {
        if (signer.code.length == 0) {
            (address recovered, ECDSA.RecoverError err, ) = ECDSA.tryRecoverCalldata(hash, signature);
            return err == ECDSA.RecoverError.NoError && recovered == signer;
        } else {
            return isValidERC1271SignatureNowCalldata(signer, hash, signature);
        }
    }

    function isValidERC1271SignatureNowCalldata(
        address signer,
        bytes32 hash,
        bytes calldata signature
    ) internal view returns (bool result) {
        bytes4 selector = IERC1271.isValidSignature.selector;
        uint256 length = signature.length;

        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, selector)
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            mstore(add(add(ptr, 0x64), length), 0)

            length := shl(5, shr(5, add(length, 0x1F)))

            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(success, and(gt(returndatasize(), 0x1f), eq(mload(0x00), selector)))
        }
    }

    function isValidERC1271SignatureNowCalldataV50(
        address signer,
        bytes32 hash,
        bytes calldata signature
    ) internal view returns (bool result) {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            let length := signature.length
            mstore(ptr, hex"1626ba7e00000000000000000000000000000000000000000000000000000000")
            mstore(add(ptr, 0x04), hash)
            mstore(add(ptr, 0x24), 0x40)
            mstore(add(ptr, 0x44), length)
            calldatacopy(add(ptr, 0x64), signature.offset, length)
            let success := staticcall(gas(), signer, ptr, add(length, 0x64), 0x00, 0x20)
            result := and(
                and(success, eq(returndatasize(), 0x20)),
                eq(mload(0x00), hex"1626ba7e00000000000000000000000000000000000000000000000000000000")
            )
        }
    }
}

/// Library helper forwarding `bytes calldata signature` (mirroring `ApprovalLogic.permit`).
library PermitHelper {
    function verifyForwarded(
        address owner,
        bytes32 hash,
        bytes calldata signature
    ) internal view returns (bool) {
        return SignatureChecker.isValidSignatureNowCalldata({
            signer: owner,
            hash: hash,
            signature: signature
        });
    }
}

contract SignatureCheckerCalldataFixture {
    mapping(address => uint256) public nonces;
    mapping(address => mapping(address => uint256)) public allowance;
    bytes32 public lastDigest;

    error InvalidSignature(address owner);

    function checkNow(address signer, bytes32 hash, bytes calldata signature) external view returns (bool) {
        return SignatureChecker.isValidSignatureNowCalldata(signer, hash, signature);
    }

    function checkERC1271(address signer, bytes32 hash, bytes calldata signature) external view returns (bool) {
        return SignatureChecker.isValidERC1271SignatureNowCalldata(signer, hash, signature);
    }

    function checkERC1271V50(address signer, bytes32 hash, bytes calldata signature) external view returns (bool) {
        return SignatureChecker.isValidERC1271SignatureNowCalldataV50(signer, hash, signature);
    }

    /// Pre-populates scratch `0x00` with the ERC-1271 magic value before calling
    /// `isValidERC1271SignatureNowCalldata`: EOA / empty / short returns must still return `false`.
    function checkERC1271WithDirtyScratch(
        address signer,
        bytes32 hash,
        bytes calldata signature
    ) external view returns (bool) {
        bytes4 magic = IERC1271.isValidSignature.selector;
        assembly ("memory-safe") {
            mstore(0x00, magic)
        }
        return SignatureChecker.isValidERC1271SignatureNowCalldata(signer, hash, signature);
    }

    /// Helper-forwarded `bytes calldata` permit with subsequent memory allocation confirming
    /// that un-advanced `mload(0x40)` causes zero corruption of live or newly allocated memory.
    function permitBySig(
        address owner,
        address spender,
        uint256 value,
        bytes calldata signature
    ) external returns (bytes32) {
        bytes memory preAlloc = abi.encode(owner, spender, value);
        bytes32 digest = keccak256(abi.encode(address(this), owner, spender, value, nonces[owner]++));
        if (!PermitHelper.verifyForwarded(owner, digest, signature)) {
            revert InvalidSignature(owner);
        }
        bytes memory postAlloc = abi.encode(preAlloc, digest, value);
        bytes32 tag = keccak256(postAlloc);
        allowance[owner][spender] = value;
        lastDigest = tag;
        return tag;
    }
}
