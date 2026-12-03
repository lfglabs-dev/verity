// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyNarrowReturnValidationSmokeTest
 * @notice Auto-generated baseline property stubs from `verity_contract` declarations.
 * @dev Source: Contracts/Smoke/NarrowReturnValidationSmoke.lean
 */
contract PropertyNarrowReturnValidationSmokeTest is YulTestBase {
    address target;
    address alice = address(0x1111);

    function setUp() public {
        target = deployYul("NarrowReturnValidationSmoke");
        require(target != address(0), "Deploy failed");
    }

    // Property 1: TODO decode and assert `callBoolView` result
    function testTODO_CallBoolView_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("callBoolView(address)", alice));
        require(ok, "callBoolView reverted unexpectedly");
        assertEq(ret.length, 32, "callBoolView ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 2: TODO decode and assert `callEnumView` result
    function testTODO_CallEnumView_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("callEnumView(address)", alice));
        require(ok, "callEnumView reverted unexpectedly");
        assertEq(ret.length, 32, "callEnumView ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 3: getSettled reads storage slot 0 and decodes the result
    function testAuto_GetSettled_ReadsConfiguredStorage() public {
        uint256 expected = uint256(1);
        vm.store(target, bytes32(uint256(0)), bytes32(uint256(expected)));
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getSettled()"));
        require(ok, "getSettled reverted unexpectedly");
        assertEq(ret.length, 32, "getSettled ABI return length mismatch (expected 32 bytes)");
        uint256 actual = abi.decode(ret, (uint256));
        assertEq(actual, expected, "getSettled should return storage slot 0");
    }
    // Property 4: getLastWord reads storage slot 1 and decodes the result
    function testAuto_GetLastWord_ReadsConfiguredStorage() public {
        uint256 expected = uint256(1);
        vm.store(target, bytes32(uint256(1)), bytes32(uint256(expected)));
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getLastWord()"));
        require(ok, "getLastWord reverted unexpectedly");
        assertEq(ret.length, 32, "getLastWord ABI return length mismatch (expected 32 bytes)");
        uint256 actual = abi.decode(ret, (uint256));
        assertEq(actual, expected, "getLastWord should return storage slot 1");
    }
}
