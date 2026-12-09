// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A genuine fallback-only contract: no ordinary function, no method-ID map, one payable fallback.
contract FallbackOnly {
    fallback() external payable {
        assembly {
            mstore(0, calldatasize())
            return(0, 32)
        }
    }
}
