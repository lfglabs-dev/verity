// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// Events with a calldata array argument log exactly what Solidity logs for the same event.
contract EventArrayParamSmokeTest is Test, YulTestBase {
    event Owners(address[] owners, uint256 t);
    event Values(uint256 t, uint256[] xs);
    event IndexedOwners(address[] indexed owners);

    address internal smoke;

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.EventArrayParamSmoke", "EventArrayParamSmoke", _smokeYulDir()
        );
    }

    function _owners() internal pure returns (address[] memory owners) {
        owners = new address[](3);
        owners[0] = address(0xA11CE);
        owners[1] = address(0xB0B);
        owners[2] = address(0xCA401);
    }

    /// Calls `smoke` and returns its single log, which must come from `smoke`.
    function _log(bytes memory callData) internal returns (Vm.Log memory) {
        vm.recordLogs();
        (bool ok,) = smoke.call(callData);
        assertTrue(ok, "emitting call reverted");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(logs.length, 1);
        assertEq(logs[0].emitter, smoke);
        return logs[0];
    }

    function _assertOwnersLog(Vm.Log memory log, address[] memory owners, uint256 t) internal pure {
        assertEq(log.topics.length, 1);
        assertEq(log.topics[0], Owners.selector);
        assertEq(log.data, abi.encode(owners, t));
    }

    function testEventArrayParamFirst() public {
        address[] memory owners = _owners();
        Vm.Log memory log = _log(abi.encodeWithSignature("first(address[],uint256)", owners, 42));
        _assertOwnersLog(log, owners, 42);
    }

    function testEventArrayParamSecondInFunction() public {
        address[] memory owners = _owners();
        Vm.Log memory log = _log(abi.encodeWithSignature("second(uint256,address[])", 42, owners));
        _assertOwnersLog(log, owners, 42);
    }

    function testEventArrayParamEmpty() public {
        address[] memory owners = new address[](0);
        Vm.Log memory log = _log(abi.encodeWithSignature("first(address[],uint256)", owners, 7));
        _assertOwnersLog(log, owners, 7);
    }

    function testEventArrayParamSecondInEvent() public {
        uint256[] memory xs = new uint256[](2);
        xs[0] = 5;
        xs[1] = 6;
        Vm.Log memory log = _log(abi.encodeWithSignature("values(uint256,uint256[])", 9, xs));
        assertEq(log.topics.length, 1);
        assertEq(log.topics[0], Values.selector);
        assertEq(log.data, abi.encode(uint256(9), xs));
    }

    function testEventArrayParamIndexed() public {
        address[] memory owners = _owners();
        Vm.Log memory log = _log(abi.encodeWithSignature("indexedOwners(address[])", owners));
        assertEq(log.topics.length, 2);
        assertEq(log.topics[0], IndexedOwners.selector);
        assertEq(log.topics[1], keccak256(abi.encodePacked(owners)));
        assertEq(log.data.length, 0);
    }
}
