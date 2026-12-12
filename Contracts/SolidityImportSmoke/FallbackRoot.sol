// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A real payable `fallback()` beside an ordinary named function: the fallback is selected by its
/// declaration kind, not by a name or a fabricated selector, and it reads the transaction's own
/// calldata bytes.
contract FallbackRoot {
    /// The ordinary selector path: `named(uint256)` returns its argument.
    function named(uint256 x) external pure returns (uint256) {
        return x;
    }

    /// Two scratch words: the raw calldata length and the first four bytes, right-aligned.
    fallback() external payable {
        assembly {
            mstore(0, calldatasize())
            mstore(32, shr(224, calldataload(0)))
            return(0, 64)
        }
    }
}
