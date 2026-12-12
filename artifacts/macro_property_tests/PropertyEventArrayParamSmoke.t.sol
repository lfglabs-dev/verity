// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "./yul/YulTestBase.sol";

/**
 * @title PropertyEventArrayParamSmokeTest
 * @notice Auto-generated baseline property stubs from `verity_contract` declarations.
 * @dev Source: Contracts/Smoke/EventArrayParamSmoke.lean
 */
contract PropertyEventArrayParamSmokeTest is YulTestBase {
    address target;
    address alice = address(0x1111);

    function setUp() public {
        target = deployYul("EventArrayParamSmoke");
        require(target != address(0), "Deploy failed");
    }

    // Property 1: first has no unexpected revert
    function testAuto_First_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("first(address[],uint256)", _singletonAddressArray(alice), uint256(1)));
        require(ok, "first reverted unexpectedly");
    }
    // Property 2: second has no unexpected revert
    function testAuto_Second_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("second(uint256,address[])", uint256(1), _singletonAddressArray(alice)));
        require(ok, "second reverted unexpectedly");
    }
    // Property 3: values has no unexpected revert
    function testAuto_Values_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("values(uint256,uint256[])", uint256(1), _singletonUintArray(1)));
        require(ok, "values reverted unexpectedly");
    }
    // Property 4: indexedOwners has no unexpected revert
    function testAuto_IndexedOwners_NoUnexpectedRevert() public {
        vm.prank(alice);
        (bool ok,) = target.call(abi.encodeWithSignature("indexedOwners(address[])", _singletonAddressArray(alice)));
        require(ok, "indexedOwners reverted unexpectedly");
    }

    function _singletonUintArray(uint256 x) internal pure returns (uint256[] memory arr) {
        arr = new uint256[](1);
        arr[0] = x;
    }

    function _singletonAddressArray(address x) internal pure returns (address[] memory arr) {
        arr = new address[](1);
        arr[0] = x;
    }
}
