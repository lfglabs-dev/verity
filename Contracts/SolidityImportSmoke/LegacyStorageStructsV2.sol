// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;
pragma experimental ABIEncoderV2;
import "./LegacyStorageStructs.sol";

contract LegacyStorageStructsV2 is LegacyStorageStructs {
    Outer public outerV2;
    function rejectMemoryParam(Single memory m) external pure returns (uint8) { return m.only; }
    function rejectMemoryReturn() external view returns (Single memory) { return single; }
}
contract LegacyStorageStructWritesV2 {
    struct Entry { uint8 tiny; bool flag; }
    mapping(address => Entry) private entries;
    function setEntry(address k, uint8 v, bool f) external { entries[k].tiny = v; entries[k].flag = f; }
    function readEntry(address k) external view returns (uint8, bool) { return (entries[k].tiny, entries[k].flag); }
}
