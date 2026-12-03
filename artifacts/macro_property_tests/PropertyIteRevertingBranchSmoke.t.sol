// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyIteRevertingBranchSmokeTest
 * @notice Auto-generated baseline property stubs from `verity_contract` declarations.
 * @dev Source: Contracts/Smoke/IteRevertingBranchSmoke.lean
 */
contract PropertyIteRevertingBranchSmokeTest is YulTestBase {
    address target;
    address alice = address(0x1111);

    function setUp() public {
        target = deployYul("IteRevertingBranchSmoke");
        require(target != address(0), "Deploy failed");
    }

    // Property 1: TODO decode and assert `pick` result
    function testTODO_Pick_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("pick(uint256[],uint256)", _singletonUintArray(1), uint256(1)));
        require(ok, "pick reverted unexpectedly");
        assertEq(ret.length, 32, "pick ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 2: TODO decode and assert `pickPlusOne` result
    function testTODO_PickPlusOne_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("pickPlusOne(uint256[],uint256)", _singletonUintArray(1), uint256(1)));
        require(ok, "pickPlusOne reverted unexpectedly");
        assertEq(ret.length, 32, "pickPlusOne ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 3: TODO decode and assert `element` result
    function testTODO_Element_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("element(uint256[],uint256)", _singletonUintArray(1), uint256(1)));
        require(ok, "element reverted unexpectedly");
        assertEq(ret.length, 32, "element ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 4: TODO decode and assert `select` result
    function testTODO_Select_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("select(uint256,uint256,uint256)", uint256(1), uint256(1), uint256(1)));
        require(ok, "select reverted unexpectedly");
        assertEq(ret.length, 32, "select ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }

    function _singletonUintArray(uint256 x) internal pure returns (uint256[] memory arr) {
        arr = new uint256[](1);
        arr[0] = x;
    }
}
