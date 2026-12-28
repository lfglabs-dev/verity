// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A non-payable forwarding `fallback()`: the whole calldata is delegated to a fixed code account
/// and the child's return or revert data ends the frame. A nonzero `msg.value` reverts with empty
/// data before the copy, so the delegate never runs.
contract NonpayableFallbackForward {
    function named(uint256 x) external pure returns (uint256) {
        return x;
    }

    fallback() external {
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), 17, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}
