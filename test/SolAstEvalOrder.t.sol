// SPDX-License-Identifier: MIT
pragma solidity >=0.8.33;

import "forge-std/Test.sol";

/// Assignment evaluation order, as SolAST's `storageWrite` and `ReifyJson` model it
/// (`Compiler/Proofs/SolidityImport/SolAST/Eval.lean`, `CERT_DESIGN.md` §10.2).
/// Measured identical under legacy codegen and via-IR (solc 0.8.35).
contract AssignOrder {
    struct P { uint64 a; uint64 b; uint128 c; }
    error KeyErr();
    error ValErr();
    error SecondErr();

    mapping(uint256 => P) public m;
    mapping(uint256 => uint256) public n;
    mapping(uint256 => mapping(uint256 => uint256)) public mm;
    uint256[] public trace;
    bool public failKey;
    bool public failVal;
    bool public failSecond;

    function setFail(bool k_, bool v_, bool w_) external { failKey = k_; failVal = v_; failSecond = w_; }
    function traceOf() external view returns (uint256[] memory) { return trace; }
    function clear() external { delete trace; }

    function k() internal returns (uint256) { trace.push(1); if (failKey) revert KeyErr(); return 7; }
    function v() internal returns (uint64) { trace.push(2); if (failVal) revert ValErr(); return 5; }
    function w() internal returns (uint64) { trace.push(3); if (failSecond) revert SecondErr(); return 9; }
    function vWrites() internal returns (uint64) { trace.push(2); m[7].b = 100; return 5; }
    function same1() internal returns (uint256) { trace.push(1); return 3; }
    function same2() internal returns (uint256) { trace.push(3); return 3; }

    function assignPacked() external { m[k()].b = v(); }
    function assignWord() external { n[k()] = v(); }
    function compoundPacked() external { m[k()].b += v(); }
    function compoundReadsAfterValue() external { m[k()].b += vWrites(); }
    function nestedKeys() external { mm[k()][w()] = v(); }
    function tuple() external { (n[k()], n[w()]) = (v(), w()); }
    function tupleWriteOrder() external { (n[same1()], n[same2()]) = (uint256(11), uint256(22)); }
    function deleteKey() external { delete m[k()]; }
    function increment() external { m[k()].b++; }
}

contract SolAstEvalOrderTest is Test {
    AssignOrder o;

    function setUp() public { o = new AssignOrder(); }

    function traceAfter(bytes memory call) internal returns (uint256[] memory t) {
        o.clear();
        (bool ok,) = address(o).call(call);
        assertTrue(ok);
        t = o.traceOf();
    }

    function revertOf(bytes memory call) internal returns (bytes4 sel) {
        (bool ok, bytes memory ret) = address(o).call(call);
        assertFalse(ok);
        sel = bytes4(ret);
    }

    function eq(uint256[] memory t, uint256[3] memory e, uint256 len) internal pure {
        require(t.length == len, "trace length");
        for (uint256 i = 0; i < len; i++) require(t[i] == e[i], "trace order");
    }

    /// value, then the key
    function testAssignValueThenKey() public {
        eq(traceAfter(abi.encodeCall(AssignOrder.assignPacked, ())), [uint256(2), 1, 0], 2);
        eq(traceAfter(abi.encodeCall(AssignOrder.assignWord, ())), [uint256(2), 1, 0], 2);
        o.setFail(true, true, true);
        assertEq(revertOf(abi.encodeCall(AssignOrder.assignPacked, ())), AssignOrder.ValErr.selector);
        assertEq(revertOf(abi.encodeCall(AssignOrder.assignWord, ())), AssignOrder.ValErr.selector);
    }

    /// `op=`: value, then the key, then the read of the old value
    function testCompoundValueKeyRead() public {
        eq(traceAfter(abi.encodeCall(AssignOrder.compoundPacked, ())), [uint256(2), 1, 0], 2);
        traceAfter(abi.encodeCall(AssignOrder.compoundReadsAfterValue, ()));
        (, uint64 b,) = o.m(7);
        assertEq(b, 105); // old value read after `vWrites` stored 100
        o.setFail(true, true, true);
        assertEq(revertOf(abi.encodeCall(AssignOrder.compoundPacked, ())), AssignOrder.ValErr.selector);
    }

    /// nested mapping: value, then the keys left to right
    function testNestedKeys() public {
        eq(traceAfter(abi.encodeCall(AssignOrder.nestedKeys, ())), [uint256(2), 1, 3], 3);
    }

    /// tuple: right-hand components, then the left-hand keys left to right; writes right to left
    function testTuple() public {
        uint256[] memory t = traceAfter(abi.encodeCall(AssignOrder.tuple, ()));
        require(t.length == 4 && t[0] == 2 && t[1] == 3 && t[2] == 1 && t[3] == 3, "tuple order");
        traceAfter(abi.encodeCall(AssignOrder.tupleWriteOrder, ()));
        assertEq(o.n(3), 11); // the first component is written last
    }

    /// `delete` and `++`: the key only
    function testDeleteAndIncrement() public {
        eq(traceAfter(abi.encodeCall(AssignOrder.deleteKey, ())), [uint256(1), 0, 0], 1);
        eq(traceAfter(abi.encodeCall(AssignOrder.increment, ())), [uint256(1), 0, 0], 1);
    }
}
