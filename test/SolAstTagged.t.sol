// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34;
import "forge-std/Test.sol";
import "../Contracts/SolidityImportSmoke/SolAstCert/Tagged.sol";

/// What solc produces for `Tagged.sol`, against which the direct checker's fixed-size bytes,
/// named-return and dead-copy rules are compared: a `bytes4` return is ABI-encoded
/// left-aligned (`sel << 224`), a `bytes32` constant is returned as is, the modifier's check
/// reverts with `WrongContext()` under `delegatecall`, a falling-through named return is
/// returned after its `require`, and `decimalsOf` reverts exactly when `tokenOf` does. Run under
/// via-IR (default profile) and legacy codegen (`FOUNDRY_VIA_IR=false`).
contract SolAstTaggedTest is Test {
    Tagged t;
    bytes32 constant ROOT = 0x1f2e3d4c5b6a79881f2e3d4c5b6a79881f2e3d4c5b6a79881f2e3d4c5b6a7900;
    bytes32 constant TAG = 0x0a1b2c3d4e5f60718293a4b5c6d7e8f90a1b2c3d4e5f60718293a4b5c6d7e8f9;

    function setUp() public { t = new Tagged(); }

    function itemSlot(uint256 id) internal pure returns (bytes32) {
        return keccak256(abi.encode(id, uint256(ROOT) + 1));
    }

    function rawWord(bytes memory cd) internal view returns (uint256) {
        (bool ok, bytes memory ret) = address(t).staticcall(cd);
        assertTrue(ok);
        assertEq(ret.length, 32);
        return uint256(bytes32(ret));
    }

    function test_bytes4_left_aligned() public {
        bytes memory cd = abi.encodeCall(Tagged.isConsuming, ());
        assertEq(rawWord(cd), 0);
        vm.store(address(t), ROOT, bytes32(uint256(1) << 160));
        uint256 sel = uint256(uint32(Tagged.isConsuming.selector));
        assertEq(rawWord(cd), sel << 224);
        assertEq(t.isConsuming(), Tagged.isConsuming.selector);
        // only the flag byte counts: an admin address alone keeps the zero answer
        vm.store(address(t), ROOT, bytes32(uint256(0xbeef)));
        assertEq(rawWord(cd), 0);
    }

    function test_bytes32_constant() public {
        assertEq(rawWord(abi.encodeCall(Tagged.tagSlot, ())), uint256(TAG));
        (bool ok, bytes memory ret) = address(t).delegatecall(abi.encodeCall(Tagged.tagSlot, ()));
        assertFalse(ok);
        assertEq(ret, abi.encodeWithSelector(Tagged.WrongContext.selector));
    }

    function test_named_return_and_dead_copy() public {
        vm.expectRevert(abi.encodeWithSelector(Tagged.NotSet.selector, uint256(5)));
        t.tokenOf(5);
        vm.expectRevert(abi.encodeWithSelector(Tagged.NotSet.selector, uint256(5)));
        t.decimalsOf(5);
        address tok = address(0x1234);
        vm.store(address(t), itemSlot(5), bytes32((uint256(18) << 160) | uint256(uint160(tok))));
        assertEq(t.tokenOf(5), tok);
        assertEq(t.decimalsOf(5), 18);
        // decimals alone (no token) still reverts
        vm.store(address(t), itemSlot(6), bytes32(uint256(6) << 160));
        vm.expectRevert(abi.encodeWithSelector(Tagged.NotSet.selector, uint256(6)));
        t.decimalsOf(6);
    }
}
