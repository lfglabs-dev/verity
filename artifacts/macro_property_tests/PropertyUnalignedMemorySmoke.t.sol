// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyUnalignedMemorySmokeTest
 * @notice Auto-generated baseline property stubs from `verity_contract` declarations.
 * @dev Source: Contracts/Smoke/UnalignedMemorySmoke.lean
 */
contract PropertyUnalignedMemorySmokeTest is YulTestBase {
    address target;
    address alice = address(0x1111);

    function setUp() public {
        target = deployYul("UnalignedMemorySmoke");
        require(target != address(0), "Deploy failed");
    }

    // Property 1: TODO decode and assert `hashOverlap` result
    function testTODO_HashOverlap_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("hashOverlap(uint256,uint256)", uint256(1), uint256(1)));
        require(ok, "hashOverlap reverted unexpectedly");
        assertEq(ret.length, 32, "hashOverlap ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 2: TODO decode and assert `loadStraddle` result
    function testTODO_LoadStraddle_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("loadStraddle(uint256,uint256)", uint256(1), uint256(1)));
        require(ok, "loadStraddle reverted unexpectedly");
        assertEq(ret.length, 32, "loadStraddle ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
}
