// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// `allocArray len` returns `len` zero words, like Solidity's `new uint256[](len)`, even when
/// the memory it takes from the free-memory pointer was written before.
contract AllocArrayZeroSmokeTest is Test, YulTestBase {
    address internal smoke;

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.AllocArrayZeroSmoke", "AllocArrayZeroSmoke", _smokeYulDir()
        );
    }

    /// An array allocated over words `7` and `8` and never written returns `[0, 0]`.
    function testAllocArrayZeroesDirtyMemory() public {
        (bool ok, bytes memory out) = smoke.call(abi.encodeWithSignature("freshAfterDirtyMemory()"));
        assertTrue(ok);
        assertEq(out, abi.encode(new uint256[](2)));
    }
}
