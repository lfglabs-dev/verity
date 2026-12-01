// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// `returnArray` of a Verity memory array (`allocArray` + `setMemoryArrayElement`) returns
/// like Solidity's `return arr` of a `T[] memory`: `abi.encode` of the words written.
contract ReturnMemoryArraySmokeTest is Test, YulTestBase {
    address internal smoke;

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.ReturnMemoryArraySmoke", "ReturnMemoryArraySmoke", _smokeYulDir()
        );
    }

    /// Two writes into a `uint256[]` memory array return `[7, 8]`.
    function testReturnMemoryArrayUintWrites() public {
        (bool ok, bytes memory out) = smoke.call(abi.encodeWithSignature("pair()"));
        assertTrue(ok);
        uint256[] memory expected = new uint256[](2);
        expected[0] = 7;
        expected[1] = 8;
        assertEq(out, abi.encode(expected));
        assertEq(abi.decode(out, (uint256[])), expected);
    }

    /// An `address[]` built in a `forEach` of a `view` function returns the addresses written.
    function testFuzzReturnMemoryArrayAddressLoop(uint8 count, uint160 first) public {
        vm.assume(uint256(first) + count <= type(uint160).max);
        (bool ok,) = smoke.call(abi.encodeWithSignature("configure(uint256,uint256)", count, first));
        assertTrue(ok);
        (bool viewOk, bytes memory out) = smoke.staticcall(abi.encodeWithSignature("owners()"));
        assertTrue(viewOk);
        address[] memory expected = new address[](count);
        for (uint256 i = 0; i < count; i++) {
            expected[i] = address(uint160(uint256(first) + i));
        }
        assertEq(out, abi.encode(expected));
        assertEq(abi.decode(out, (address[])), expected);
    }

    /// A write past the array's end reverts instead of writing past it.
    function testReturnMemoryArrayWritePastEndReverts() public {
        (bool ok,) = smoke.call(abi.encodeWithSignature("writePastEnd()"));
        assertFalse(ok);
    }
}
