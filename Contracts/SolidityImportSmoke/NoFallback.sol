// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A complete contract with an ordinary function and **no fallback**: short and unknown payloads
/// must revert with exactly `0x`, never be absorbed by a fabricated entrypoint.
contract NoFallback {
    function named(uint256 x) external pure returns (uint256) {
        return x;
    }
}
