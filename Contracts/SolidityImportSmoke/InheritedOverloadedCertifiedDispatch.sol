// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @notice Root level declaring the 1-arg nonpayable `credit` overload.
contract InheritedScalarRoot {
    uint256 public total;

    function credit(uint256 amount) external returns (uint256) {
        total += amount;
        return total;
    }
}

/// @notice Middle level declaring the 2-arg payable `credit` overload while inheriting the 1-arg one.
contract InheritedScalarMid is InheritedScalarRoot {
    function credit(uint256 amount, uint256 bonus) external payable returns (uint256) {
        total += amount + bonus + msg.value;
        return total;
    }
}

/// @notice Leaf contract declaring neither `credit` overload itself: both arrive by inheritance
/// from two different levels of the hierarchy.
contract InheritedScalarLeaf is InheritedScalarMid {
    function leafTag() external pure returns (uint256) {
        return 7;
    }
}

/// @notice Root level declaring the 3-arg `(uint256,uint64,bytes)` nonpayable `handle` overload.
contract InheritedBytesRoot {
    uint256 public lastId;

    function handle(uint256 id, uint64 tag, bytes calldata payload) external returns (uint256) {
        lastId = id + uint256(tag) + payload.length;
        return lastId;
    }
}

/// @notice Middle level declaring the 4-arg `(uint256,uint64,bytes,bytes)` payable `handle` overload.
contract InheritedBytesMid is InheritedBytesRoot {
    function handle(
        uint256 id,
        uint64 tag,
        bytes calldata payload,
        bytes calldata extra
    ) external payable returns (uint256) {
        lastId = id + uint256(tag) + payload.length + extra.length + msg.value;
        return lastId;
    }
}

/// @notice Leaf contract declaring neither `handle` overload itself: both arrive by inheritance
/// from two different levels of the hierarchy.
contract InheritedBytesLeaf is InheritedBytesMid {
    function version() external pure returns (uint256) {
        return 2;
    }
}
