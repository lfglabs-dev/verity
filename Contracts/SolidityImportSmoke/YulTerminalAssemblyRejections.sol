// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Fail-closed rejection boundaries for terminal inline-assembly roots.
contract YulTerminalAssemblyRejections {
    function unboundedMstore(uint256 off, uint256 v) external pure returns (uint256) {
        assembly {
            mstore(off, v)
            return(0, 32)
        }
    }

    function beyondLimitMstore(uint256 v) external pure returns (uint256) {
        assembly {
            mstore(0x1000, v)
            return(0, 32)
        }
    }

    function beyondLimitMstore8(uint256 v) external pure returns (uint256) {
        assembly {
            mstore8(0x0ff0, v)
            return(0, 32)
        }
    }

    function unalignedReturn(uint256 v) external pure returns (uint256) {
        assembly {
            mstore(0, v)
            return(0, 0x51)
        }
    }
}
