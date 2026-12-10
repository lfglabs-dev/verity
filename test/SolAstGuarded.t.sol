// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34;
import "forge-std/Test.sol";
import "../Contracts/SolidityImportSmoke/SolAstCert/Guarded.sol";

/// What solc produces for `Guarded.sol`, against which the direct checker's guard, named-return
/// and captured-return rules are compared: the library cast returns the value below `2^32` and
/// reverts with `Overflowed(32, x)` from `2^32`; a named return falls through; a modifier around
/// a function with a return value returns it, or reverts with `TooLarge(x)`. Run under via-IR
/// (default profile) and legacy codegen (`FOUNDRY_VIA_IR=false`).
contract SolAstGuardedTest is Test {
    Guarded g;

    function setUp() public { g = new Guarded(); }

    function test_narrow() public {
        assertEq(g.narrow(0), 0);
        assertEq(g.narrow(2 ** 32 - 1), 2 ** 32 - 1);
        assertEq(g.narrowPlus(2 ** 32 - 1), 2 ** 32);
        vm.expectRevert(abi.encodeWithSelector(NarrowCast.Overflowed.selector, uint8(32), 2 ** 32));
        g.narrow(2 ** 32);
        vm.expectRevert(
            abi.encodeWithSelector(NarrowCast.Overflowed.selector, uint8(32), type(uint256).max));
        g.narrowPlus(type(uint256).max);
    }

    function test_bytes() public {
        (bool ok, bytes memory ret) = address(g).call(abi.encodeCall(Guarded.narrow, (2 ** 32)));
        assertFalse(ok);
        assertEq(ret, hex"f3ccbf0000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000100000000");
    }

    function test_named_and_captured() public {
        assertEq(g.named(12345), 12345);
        assertEq(g.captured(10), 7);
        vm.expectRevert(abi.encodeWithSelector(Guarded.TooLarge.selector, uint256(11)));
        g.captured(11);
    }
}
