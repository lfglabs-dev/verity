// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// An `if`-expression runs only its taken branch, as in the EDSL: an out-of-range array read in
/// the untaken branch does not revert, and one in the taken branch does.
contract IteRevertingBranchSmokeTest is Test, YulTestBase {
    address internal smoke;

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.IteRevertingBranchSmoke", "IteRevertingBranchSmoke", _smokeYulDir()
        );
    }

    function _call(bytes memory callData) internal returns (bool ok, uint256 value) {
        bytes memory out;
        (ok, out) = smoke.call(callData);
        if (ok) value = abi.decode(out, (uint256));
    }

    /// `pick([], 0)` takes the `then` branch and returns 1; `pick([], 1)` reads out of range.
    function testIteRevertingBranchUntakenDoesNotRevert() public {
        uint256[] memory empty = new uint256[](0);
        (bool ok, uint256 value) = _call(abi.encodeWithSignature("pick(uint256[],uint256)", empty, 0));
        assertTrue(ok, "pick([], 0) must not evaluate the untaken array read");
        assertEq(value, 1);

        (ok,) = _call(abi.encodeWithSignature("pick(uint256[],uint256)", empty, 1));
        assertFalse(ok, "pick([], 1) reads element 0 of an empty array and must revert");
    }

    function testIteRevertingBranchTakenReads() public {
        uint256[] memory xs = new uint256[](1);
        xs[0] = 7;
        (bool ok, uint256 value) = _call(abi.encodeWithSignature("pick(uint256[],uint256)", xs, 1));
        assertTrue(ok);
        assertEq(value, 7);

        (ok, value) = _call(abi.encodeWithSignature("pickPlusOne(uint256[],uint256)", xs, 1));
        assertTrue(ok);
        assertEq(value, 8);
    }

    function testIteRevertingBranchReassignment() public {
        uint256[] memory empty = new uint256[](0);
        (bool ok, uint256 value) = _call(abi.encodeWithSignature("pickPlusOne(uint256[],uint256)", empty, 0));
        assertTrue(ok, "pickPlusOne([], 0) must not evaluate the untaken array read");
        assertEq(value, 1);

        (ok,) = _call(abi.encodeWithSignature("pickPlusOne(uint256[],uint256)", empty, 1));
        assertFalse(ok);
    }

    function testIteRevertingBranchNestedReadReverts() public {
        uint256[] memory xs = new uint256[](1);
        (bool ok,) = _call(abi.encodeWithSignature("element(uint256[],uint256)", xs, 1));
        assertFalse(ok, "an out-of-range read reverts");
    }

    function testIteRevertingBranchPureSelect() public {
        (bool ok, uint256 value) = _call(abi.encodeWithSignature("select(uint256,uint256,uint256)", 3, 4, 0));
        assertTrue(ok);
        assertEq(value, 3);
        (ok, value) = _call(abi.encodeWithSignature("select(uint256,uint256,uint256)", 3, 4, 1));
        assertTrue(ok);
        assertEq(value, 4);
    }
}
