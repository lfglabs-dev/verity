// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34;
import "forge-std/Test.sol";
import "../Contracts/SolidityImportSmoke/SolAstCert/Paired.sol";

/// What solc produces for `Paired.sol`, against which the direct checker's two-value callee
/// returns, error-argument preludes, `!((mode & 1) != 0)`, and void calls inside `unchecked`
/// are compared. Run under via-IR (default profile) and legacy codegen (`FOUNDRY_VIA_IR=false`).
contract SolAstPairedTest is Test {
    Paired private p;
    bytes32 private constant ROOT =
        0x5a6b7c8d9e0fa1b2c3d4e5f60718293a4b5c6d7e8f9a0b1c2d3e4f5a6b7c8d00;

    function setUp() public {
        p = new Paired();
    }

    function test_pairFlags_two_return_callee() public {
        bytes32 slot = keccak256(abi.encode(uint256(42), uint256(ROOT) + 1));
        vm.store(address(p), slot, bytes32((uint256(1) << 8) | uint256(1)));
        (bool lo, bool hi) = p.pairFlags(42);
        assertTrue(lo);
        assertTrue(hi);

        vm.store(address(p), slot, bytes32(uint256(1) << 8));
        (lo, hi) = p.pairFlags(42);
        assertFalse(lo);
        assertTrue(hi);
    }

    function test_checkBound_requireCustom_args() public {
        assertEq(p.checkBound(50), 50);
        vm.expectRevert(abi.encodeWithSelector(Paired.OutOfRange.selector, 300, 44));
        p.checkBound(300);
    }

    function test_guardActive_lnot_and_revert_args() public {
        assertEq(p.guardActive(7), 7);
        vm.expectRevert(abi.encodeWithSelector(Paired.OutOfRange.selector, 0, 0));
        p.guardActive(0);

        vm.store(address(p), ROOT, bytes32(uint256(1)));
        vm.expectRevert(abi.encodeWithSelector(Paired.ModeLocked.selector, 7));
        p.guardActive(7);
    }

    function test_uncheckedWrite_void_call() public {
        p.uncheckedWrite(9, 12345);
        bytes32 slot = keccak256(abi.encode(uint256(9), uint256(ROOT) + 2));
        assertEq(uint256(vm.load(address(p), slot)), 12345);
    }
}
