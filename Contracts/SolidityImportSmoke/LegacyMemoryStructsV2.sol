// SPDX-License-Identifier: MIT
pragma solidity 0.7.6; pragma experimental ABIEncoderV2;
import "./LegacyMemoryStructs.sol";
contract LegacyMemoryStructsV2 is LegacyMemoryStructs {
    function rejectExtMemParam(Single memory s) external pure returns (uint8) { return s.only; }
    function rejectPubMemParam(Single memory s) public pure returns (uint8) { return s.only; }
    function rejectExtCdParam(Single calldata s) external pure returns (uint8) { return s.only; }
    function rejectExtMemRet() external pure returns (Single memory) { return Single(1); }
    function rejectPubMemRet() public pure returns (Single memory) { return Single(1); }
    function rejectExtTupRet() external pure returns (uint8, Single memory) { return (1, Single(2)); }
    event BadStructEvent(Single s); event BadStructIdx(Single indexed s);
    function rejectEventStruct() external { Single memory s = Single(1); emit BadStructEvent(s); }
    function rejectEventStructIdx() external { Single memory s = Single(1); emit BadStructIdx(s); }
}
