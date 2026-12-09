// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A fallback declared on the base contract and inherited unchanged by the derived one.
contract FallbackBase {
    fallback() external payable {
        assembly {
            mstore(0, calldatasize())
            return(0, 32)
        }
    }
}

contract InheritedFallback is FallbackBase {
    function named(uint256 x) external pure returns (uint256) {
        return x;
    }
}
