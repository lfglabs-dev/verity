// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A non-payable `fallback()` declared on a base and inherited unchanged.
contract NonpayableFallbackBase {
    fallback() external {
        assembly {
            mstore(0, calldatasize())
            return(0, 32)
        }
    }
}

contract NonpayableFallbackInherited is NonpayableFallbackBase {
    function named(uint256 x) external pure returns (uint256) {
        return x;
    }
}

/// A virtual non-payable `fallback()` overridden by the derived contract: the derived body is the
/// effective one.
abstract contract NonpayableFallbackVirtual {
    fallback() external virtual {
        assembly {
            mstore(0, 1)
            return(0, 32)
        }
    }
}

contract NonpayableFallbackOverride is NonpayableFallbackVirtual {
    function named(uint256 x) external pure returns (uint256) {
        return x;
    }

    fallback() external override {
        assembly {
            mstore(0, add(calldatasize(), 100))
            return(0, 32)
        }
    }
}
