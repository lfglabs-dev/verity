// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

/// A nonpayable `fallback()` beside an ordinary named function: the fallback accepts zero-value
/// raw calls and rejects nonzero-value calls with an empty revert.
contract NonpayableFallback {
    /// Ordinary selector path returning its argument.
    function named(uint256 x) external pure returns (uint256) {
        return x;
    }

    /// Two scratch words: raw calldata length and leading four bytes, right-aligned.
    fallback() external {
        assembly {
            mstore(0, calldatasize())
            mstore(32, shr(224, calldataload(0)))
            return(0, 64)
        }
    }
}

/// A nonpayable proxy `fallback()` matching the whole-calldata `delegatecall` pattern.
contract NonpayableProxyFallback {
    address private immutable _TARGET;

    constructor(address target) {
        _TARGET = target;
    }

    fallback() external {
        address target = _TARGET;
        assembly {
            calldatacopy(0, 0, calldatasize())
            let result := delegatecall(gas(), target, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch result
            case 0 {
                revert(0, returndatasize())
            }
            default {
                return(0, returndatasize())
            }
        }
    }
}

