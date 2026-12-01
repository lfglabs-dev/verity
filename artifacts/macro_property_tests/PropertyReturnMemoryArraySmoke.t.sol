// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyReturnMemoryArraySmokeTest
 * @notice Auto-generated baseline property stubs from `verity_contract` declarations.
 * @dev Source: Contracts/Smoke/ReturnMemoryArraySmoke.lean
 */
contract PropertyReturnMemoryArraySmokeTest is YulTestBase {
    address target;
    address alice = address(0x1111);

    function setUp() public {
        target = deployYul("ReturnMemoryArraySmoke");
        require(target != address(0), "Deploy failed");
    }

    // Property 1: configure has no unexpected revert
    function testAuto_Configure_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("configure(uint256,uint256)", uint256(1), uint256(1)));
        require(ok, "configure reverted unexpectedly");
    }
}
