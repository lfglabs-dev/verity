// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Generic whole-calldata copy + trailing word stores + terminal delegatecall fixture.
/// A proxy forwards the caller's raw calldata plus a fixed-width metadata suffix to an
/// implementation address obtained through a preceding static call.
contract WholeCalldataAppendFixture {
    address internal immutable beacon;
    uint256 internal immutable trailingLength;
    bytes32 internal immutable word0;
    bytes32 internal immutable word1;
    bytes32 internal immutable word2;
    bytes32 internal immutable word3;

    constructor(address beacon_, uint256 trailingLength_, bytes32 w0, bytes32 w1,
        bytes32 w2, bytes32 w3) {
        beacon = beacon_;
        trailingLength = trailingLength_;
        word0 = w0;
        word1 = w1;
        word2 = w2;
        word3 = w3;
    }

    fallback() external payable {
        address beacon_ = beacon;
        uint256 trailingLength_ = trailingLength;
        bytes32 word0_ = word0;
        bytes32 word1_ = word1;
        bytes32 word2_ = word2;
        bytes32 word3_ = word3;

        assembly {
            mstore(0, 0x5c60da1b00000000000000000000000000000000000000000000000000000000)
            let result := staticcall(gas(), beacon_, 0, 4, 0, 32)
            let implementation := mload(0)

            if gt(trailingLength_, 128) { revert(0, 0) }
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), word0_)
            mstore(add(32, calldatasize()), word1_)
            mstore(add(64, calldatasize()), word2_)
            mstore(add(96, calldatasize()), word3_)
            result := delegatecall(gas(), implementation, 0, add(trailingLength_, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())

            switch result
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    /// Same closed shape with a nonzero destination (0x80) and two metadata words.
    function forwardAtOffset() external payable {
        bytes32 a = bytes32(uint256(0x1111));
        bytes32 b = bytes32(uint256(0x2222));

        assembly {
            mstore(0, 0x5c60da1b00000000000000000000000000000000000000000000000000000000)
            let r := staticcall(gas(), 7, 0, 4, 0, 32)
            let impl := mload(0)

            calldatacopy(128, 0, calldatasize())
            mstore(add(128, calldatasize()), a)
            mstore(add(160, calldatasize()), b)
            r := delegatecall(gas(), impl, 128, add(40, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())

            switch r
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    // Positive control: a declared result variable and a source-guarded length. Each near-miss
    // below differs from this function in one respect.
    function declaredResult(bytes32 a, uint256 n) external payable {
        assembly {
            if gt(n, 32) { revert(0, 0) }
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), a)
            let r := delegatecall(gas(), 7, 0, add(n, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch r
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    // Fail-closed near-miss: metadata stores are not consecutive.
    function missingStoreRejected(bytes32 a, bytes32 b, uint256 n) external payable {
        assembly {
            if gt(n, 32) { revert(0, 0) }
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), a)
            mstore(add(96, calldatasize()), b)
            let r := delegatecall(gas(), 7, 0, add(n, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch r
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    // Fail-closed near-miss: statements after the terminal return/revert switch.
    function continuationRejected(bytes32 a, uint256 n) external payable {
        assembly {
            if gt(n, 32) { revert(0, 0) }
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), a)
            let r := delegatecall(gas(), 7, 0, add(n, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch r
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
            mstore(0, 1)
        }
    }

    // Fail-closed near-miss: return/revert does not forward the child's full returndata.
    function trimmedReturnRejected(bytes32 a, uint256 n) external payable {
        assembly {
            if gt(n, 32) { revert(0, 0) }
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), a)
            let r := delegatecall(gas(), 7, 0, add(n, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch r
            case 0 { revert(0, 0) }
            default { return(0, returndatasize()) }
        }
    }

    // Fail-closed near-miss: nothing bounds the length by the initialized metadata.
    function unguardedLengthRejected(bytes32 a, uint256 n) external payable {
        assembly {
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), a)
            let r := delegatecall(gas(), 7, 0, add(n, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch r
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    // Fail-closed near-miss: the literal length exceeds the one metadata word.
    function overlongLiteralRejected(bytes32 a) external payable {
        assembly {
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), a)
            let r := delegatecall(gas(), 7, 0, add(33, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch r
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    // Fail-closed near-miss: the source guard admits one byte past the metadata word.
    function looseGuardRejected(bytes32 a, uint256 n) external payable {
        assembly {
            if gt(n, 33) { revert(0, 0) }
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), a)
            let r := delegatecall(gas(), 7, 0, add(n, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch r
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    // Fail-closed near-miss: the source guard bounds another variable.
    function otherGuardRejected(bytes32 a, uint256 m, uint256 n) external payable {
        assembly {
            if gt(m, 32) { revert(0, 0) }
            calldatacopy(0, 0, calldatasize())
            mstore(calldatasize(), a)
            let r := delegatecall(gas(), 7, 0, add(n, calldatasize()), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch r
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}
