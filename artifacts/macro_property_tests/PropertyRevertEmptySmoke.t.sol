// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyRevertEmptySmokeTest
 * @notice Auto-generated baseline property stubs from `verity_contract` declarations.
 * @dev Source: Contracts/Smoke/RevertEmptySmoke.lean
 */
contract PropertyRevertEmptySmokeTest is YulTestBase {
    address target;
    address alice = address(0x1111);

    function setUp() public {
        target = deployYul("RevertEmptySmoke");
        require(target != address(0), "Deploy failed");
    }

    // Property 1: stopIf has no unexpected revert
    function testAuto_StopIf_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("stopIf(bool)", true));
        require(ok, "stopIf reverted unexpectedly");
    }
}
