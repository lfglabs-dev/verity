// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract PaddedCalldataInput {
    uint256 constant TRAILER = 64;

    fallback() external payable {
        address target = msg.sender;
        assembly {
            let n := sub(calldatasize(), TRAILER)
            mstore(0, 0x1234567800000000000000000000000000000000000000000000000000000000)
            mstore(4, address())
            mstore(36, caller())
            mstore(68, callvalue())
            mstore(100, 128)
            mstore(132, n)
            calldatacopy(164, 0, n)
            mstore(add(164, n), 0)
            let ok := call(gas(), target, callvalue(), 0, add(164, and(add(n, 31), not(31))), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(64, sub(returndatasize(), 64)) }
        }
    }
}
