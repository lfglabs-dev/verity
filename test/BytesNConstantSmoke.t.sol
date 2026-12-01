// SPDX-License-Identifier: MIT
pragma solidity ^0.8.33;

import "forge-std/Test.sol";
import "./yul/YulTestBase.sol";

/// A `Bytes4` constant compiled by Verity behaves like Solidity's
/// `bytes4 constant SELECTOR = 0x12345678`: left-aligned in its 32-byte word.
contract BytesNConstantSmokeTest is Test, YulTestBase {
    bytes4 internal constant SELECTOR = 0x12345678;
    address internal smoke;

    function setUp() public {
        smoke = deployCompiledVerityModule(
            "Contracts.Smoke.BytesNConstantSmoke", "BytesNConstantSmoke", _smokeYulDir()
        );
    }

    /// The constant returns like Solidity's `bytes4`: left-aligned in the ABI word.
    function testConstantReturnIsSolidity() public {
        (bool ok, bytes memory out) = smoke.call(abi.encodeWithSignature("selectorConstant()"));
        assertTrue(ok);
        assertEq(out, abi.encode(SELECTOR));
        assertEq(abi.decode(out, (bytes4)), SELECTOR);
    }

    /// `key == selector` compares against the left-aligned constant.
    function testFuzzConstantComparisonIsSolidity(bytes4 other) public {
        vm.assume(other != SELECTOR);
        (bool ok, bytes memory out) = smoke.call(abi.encodeWithSignature("isSelector(bytes4)", SELECTOR));
        assertTrue(ok);
        assertTrue(abi.decode(out, (bool)));
        (ok, out) = smoke.call(abi.encodeWithSignature("isSelector(bytes4)", other));
        assertTrue(ok);
        assertFalse(abi.decode(out, (bool)));
    }
}
