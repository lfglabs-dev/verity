// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// The compiled unaligned `mstore` + `keccak256` and `mstore` + `mload` compute what the EVM
/// byte layout gives, as the EDSL does (`Contracts/Smoke/UnalignedMemorySmoke.lean`,
/// `hashOverlap_is_keccak`).
contract UnalignedMemorySmokeTest is Test, YulTestBase {
    address internal smoke;

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.UnalignedMemorySmoke", "UnalignedMemorySmoke", _smokeYulDir()
        );
    }

    function testFuzzHashOverlap(uint256 a, uint256 b) public {
        (bool ok, bytes memory out) =
            smoke.call(abi.encodeWithSignature("hashOverlap(uint256,uint256)", a, b));
        assertTrue(ok);
        assertEq(abi.decode(out, (bytes32)), keccak256(abi.encodePacked(bytes2(bytes32(a)), b)));
    }

    function testFuzzLoadStraddle(uint256 a, uint256 c) public {
        (bool ok, bytes memory out) =
            smoke.call(abi.encodeWithSignature("loadStraddle(uint256,uint256)", a, c));
        assertTrue(ok);
        assertEq(abi.decode(out, (uint256)), (a << 32) | (c >> 224));
    }
}
