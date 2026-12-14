// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyTransientStorageExecutableSmokeTest
 * @notice Auto-generated baseline property stubs from `verity_contract` declarations.
 * @dev Source: Contracts/Smoke/TransientStorageExecutableSmoke.lean
 */
contract PropertyTransientStorageExecutableSmokeTest is YulTestBase {
    address target;
    address alice = address(0x1111);

    function setUp() public {
        target = deployYul("TransientStorageExecutableSmoke");
        require(target != address(0), "Deploy failed");
    }

    // Property 1: setFlag has no unexpected revert
    function testAuto_SetFlag_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("setFlag(uint256)", uint256(1)));
        require(ok, "setFlag reverted unexpectedly");
    }
    // Property 2: TODO decode and assert `getFlag` result
    function testTODO_GetFlag_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getFlag()"));
        require(ok, "getFlag reverted unexpectedly");
        assertEq(ret.length, 32, "getFlag ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 3: setPersisted has no unexpected revert
    function testAuto_SetPersisted_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("setPersisted(uint256)", uint256(1)));
        require(ok, "setPersisted reverted unexpectedly");
    }
    // Property 4: getPersisted reads storage slot 100 and decodes the result
    function testAuto_GetPersisted_ReadsConfiguredStorage() public {
        uint256 expected = uint256(1);
        vm.store(target, bytes32(uint256(100)), bytes32(uint256(expected)));
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getPersisted()"));
        require(ok, "getPersisted reverted unexpectedly");
        assertEq(ret.length, 32, "getPersisted ABI return length mismatch (expected 32 bytes)");
        uint256 actual = abi.decode(ret, (uint256));
        assertEq(actual, expected, "getPersisted should return storage slot 100");
    }
    // Property 5: setDelta has no unexpected revert
    function testAuto_SetDelta_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("setDelta(int256)", int256(1)));
        require(ok, "setDelta reverted unexpectedly");
    }
    // Property 6: TODO decode and assert `getDelta` result
    function testTODO_GetDelta_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getDelta()"));
        require(ok, "getDelta reverted unexpectedly");
        assertEq(ret.length, 32, "getDelta ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 7: TODO decode and assert `addToDelta` result
    function testTODO_AddToDelta_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("addToDelta(int256)", int256(1)));
        require(ok, "addToDelta reverted unexpectedly");
        assertEq(ret.length, 32, "addToDelta ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 8: setActor has no unexpected revert
    function testAuto_SetActor_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("setActor(address)", alice));
        require(ok, "setActor reverted unexpectedly");
    }
    // Property 9: TODO decode and assert `getActor` result
    function testTODO_GetActor_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getActor()"));
        require(ok, "getActor reverted unexpectedly");
        assertEq(ret.length, 32, "getActor ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 10: setPersistedOwner has no unexpected revert
    function testAuto_SetPersistedOwner_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("setPersistedOwner(address)", alice));
        require(ok, "setPersistedOwner reverted unexpectedly");
    }
    // Property 11: getPersistedOwner reads storage slot 102 and decodes the result
    function testAuto_GetPersistedOwner_ReadsConfiguredStorage() public {
        address expected = alice;
        vm.store(target, bytes32(uint256(102)), bytes32(uint256(uint160(expected))));
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getPersistedOwner()"));
        require(ok, "getPersistedOwner reverted unexpectedly");
        assertEq(ret.length, 32, "getPersistedOwner ABI return length mismatch (expected 32 bytes)");
        address actual = abi.decode(ret, (address));
        assertEq(actual, expected, "getPersistedOwner should return storage slot 102");
    }
    // Property 12: setPackedTransient has no unexpected revert
    function testAuto_SetPackedTransient_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("setPackedTransient(bool,address,uint8)", true, alice, uint8(27)));
        require(ok, "setPackedTransient reverted unexpectedly");
    }
    // Property 13: TODO decode and assert `getPackedBool` result
    function testTODO_GetPackedBool_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getPackedBool()"));
        require(ok, "getPackedBool reverted unexpectedly");
        assertEq(ret.length, 32, "getPackedBool ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 14: TODO decode and assert `getPackedAddr` result
    function testTODO_GetPackedAddr_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getPackedAddr()"));
        require(ok, "getPackedAddr reverted unexpectedly");
        assertEq(ret.length, 32, "getPackedAddr ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 15: TODO decode and assert `getPackedSmall` result
    function testTODO_GetPackedSmall_DecodeAndAssert() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getPackedSmall()"));
        require(ok, "getPackedSmall reverted unexpectedly");
        assertEq(ret.length, 32, "getPackedSmall ABI return length mismatch (expected 32 bytes)");
        // TODO(#1011): decode `ret` and assert the concrete postcondition from Lean theorem.
        ret;
    }
    // Property 16: setPersistedAtPackedSlot has no unexpected revert
    function testAuto_SetPersistedAtPackedSlot_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("setPersistedAtPackedSlot(uint256)", uint256(1)));
        require(ok, "setPersistedAtPackedSlot reverted unexpectedly");
    }
    // Property 17: getPersistedAtPackedSlot reads storage slot 103 and decodes the result
    function testAuto_GetPersistedAtPackedSlot_ReadsConfiguredStorage() public {
        uint256 expected = uint256(1);
        vm.store(target, bytes32(uint256(103)), bytes32(uint256(expected)));
        vm.prank(alice);
        (bool ok, bytes memory ret) = target.call(abi.encodeWithSignature("getPersistedAtPackedSlot()"));
        require(ok, "getPersistedAtPackedSlot reverted unexpectedly");
        assertEq(ret.length, 32, "getPersistedAtPackedSlot ABI return length mismatch (expected 32 bytes)");
        uint256 actual = abi.decode(ret, (uint256));
        assertEq(actual, expected, "getPersistedAtPackedSlot should return storage slot 103");
    }
}
