// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;
pragma experimental ABIEncoderV2;
import "./LegacyBytesMemory.sol";

contract LegacyBytesMemoryV2 is LegacyBytesMemory {
    function declaredInV2(bytes memory data) external pure returns (uint256) { return data.length; }
}
