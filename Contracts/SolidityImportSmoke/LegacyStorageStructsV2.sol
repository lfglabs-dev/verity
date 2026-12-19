// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;
pragma experimental ABIEncoderV2;
import "./LegacyStorageStructs.sol";

contract LegacyStorageStructsV2 is LegacyStorageStructs {
    Outer public outerV2;
    function rejectMemoryParam(Single memory m) external pure returns (uint8) { return m.only; }
    function rejectMemoryReturn() external view returns (Single memory) { return single; }
}
