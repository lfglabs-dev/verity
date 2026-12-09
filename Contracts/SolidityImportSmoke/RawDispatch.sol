// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A contract whose three routes are distinguishable by the *bytes* of the call:
/// an ordinary named function, a second ordinary function with a short selector, and a payable
/// fallback that reads `calldataload(1)` — one byte into the selector — so a fallback reached from a
/// three-byte prefix is observably different from an ordinary call.
contract RawDispatch {
    /// Ordinary selector path: returns its argument.
    function named(uint256 x) external pure returns (uint256) {
        return x;
    }

    /// A second ordinary function, so the fallback is not the only entrypoint.
    function edge1169() external pure returns (uint256) {
        return 9;
    }

    /// One word read one byte into the payload: the fallback's own view of the raw bytes.
    fallback() external payable {
        assembly {
            mstore(0, calldataload(1))
            return(0, 32)
        }
    }
}
