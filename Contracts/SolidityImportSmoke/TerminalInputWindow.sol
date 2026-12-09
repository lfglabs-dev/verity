// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract TerminalInputWindow {
    function window() external payable {
        assembly {
            mstore(100, 128)
            calldatacopy(132, calldatasize(), 4)
            pop(call(gas(), caller(), callvalue(), 100, 36, 0, 0))
            return(0, 0)
        }
    }

    function relay(address target) external {
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), target, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    fallback() external payable {
        assembly {
            calldatacopy(13, 0, calldatasize())
            return(13, calldatasize())
        }
    }
}
