// SPDX-License-Identifier: MIT
pragma solidity >=0.8.33;
import "forge-std/Test.sol";
/// Revert data of `require` and `revert` without a message, as SolAST models it
/// (`SolStmt.reqEmpty`, `CERT_DESIGN.md` §10.5). Same result with legacy codegen and via-IR.
contract RevertsNoMessage {
    uint256 public x;
    function reqNoMsg(uint256 v) external { require(v < 10); x = v; }
    function reqEmptyMsg(uint256 v) external { require(v < 10, ""); x = v; }
    function bareRevert(uint256 v) external { if (v >= 10) revert(); x = v; }
    function revertEmptyMsg(uint256 v) external { if (v >= 10) revert(""); x = v; }
}
contract SolAstRevertDataTest is Test {
    RevertsNoMessage r;
    function setUp() public { r = new RevertsNoMessage(); }
    function data(bytes memory c) internal returns (bytes memory ret) {
        bool ok; (ok, ret) = address(r).call(c); assertFalse(ok);
    }
    function testRevertData() public {
        assertEq(data(abi.encodeCall(RevertsNoMessage.reqNoMsg, (11))).length, 0);
        assertEq(data(abi.encodeCall(RevertsNoMessage.bareRevert, (11))).length, 0);
        assertEq(data(abi.encodeCall(RevertsNoMessage.reqEmptyMsg, (11))), abi.encodeWithSignature("Error(string)", ""));
        assertEq(data(abi.encodeCall(RevertsNoMessage.revertEmptyMsg, (11))), abi.encodeWithSignature("Error(string)", ""));
    }
}
