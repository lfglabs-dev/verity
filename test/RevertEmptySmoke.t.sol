// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// `revertEmpty` compiles to `revert(0, 0)`: empty revert data, no state change, as the
/// executable theorems of `Contracts/Smoke/RevertEmptySmoke.lean` state.
contract RevertEmptySmokeTest is Test, YulTestBase {
    address internal smoke;

    function setUp() public {
        smoke = deployCompiledVerityModule("Contracts.Smoke.RevertEmptySmoke", "RevertEmptySmoke", _smokeYulDir());
    }

    function testRevertEmptyRevertsWithNoData() public {
        (bool ok, bytes memory data) = smoke.call(abi.encodeWithSignature("stopIf(bool)", true));
        assertFalse(ok);
        assertEq(data.length, 0);
        assertEq(vm.load(smoke, bytes32(0)), bytes32(0));
    }

    function testNoRevertWritesMarker() public {
        (bool ok, bytes memory data) = smoke.call(abi.encodeWithSignature("stopIf(bool)", false));
        assertTrue(ok);
        assertEq(data.length, 0);
        assertEq(uint256(vm.load(smoke, bytes32(0))), 1);
    }
}
