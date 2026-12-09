// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract InlineWholeCalldataDelegate {
    fallback() external payable {
        forward(address(17));
        revert(); // The assembly return exits the frame, not just forward().
    }

    function forward(address target) private {
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), target, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}
