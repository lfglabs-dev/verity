// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyVoidCallCodeCheckSmokeTest
 * @notice Auto-generated baseline property stubs from `verity_contract` declarations.
 * @dev Source: Contracts/Smoke/VoidCallCodeCheckSmoke.lean
 */
contract PropertyVoidCallCodeCheckSmokeTest is YulTestBase {
    address target;
    address alice = address(0x1111);

    function setUp() public {
        target = deployYul("VoidCallCodeCheckSmoke");
        require(target != address(0), "Deploy failed");
    }

    // Property 1: getSettled reads storage slot 0 and decodes the result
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
    // Property 2: getLastValue reads storage slot 1 and decodes the result
    function testAuto_GetLastValue_ReadsConfiguredStorage() public {
        uint256 expected = uint256(1);
        vm.store(target, bytes32(uint256(1)), bytes32(uint256(expected)));
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getLastValue()"));
        require(ok, "getLastValue reverted unexpectedly");
        assertEq(ret.length, 32, "getLastValue ABI return length mismatch (expected 32 bytes)");
        uint256 actual = abi.decode(ret, (uint256));
        assertEq(actual, expected, "getLastValue should return storage slot 1");
    }
}
