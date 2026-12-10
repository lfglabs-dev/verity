// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34;
import "forge-std/Test.sol";
import "../Contracts/SolidityImportSmoke/SolAstCert/Rostered.sol";

/// What solc produces for `Rostered.sol`, against which the direct checker's struct-member
/// pointer arguments are compared: a set at word offset 0 of the root keeps its positions at
/// `root + 4` (after `uint256[4]`), the group sets at word offsets 1 and 6 of the mapping entry
/// keep them at `entry + 1 + 4` and `entry + 6 + 4`, and `contains` tests the position word for
/// zero. Run under via-IR (default profile) and legacy codegen (`FOUNDRY_VIA_IR=false`).
contract SolAstRosteredTest is Test {
    Rostered r;
    bytes32 constant ROOT = 0x5e6f7a8b9cadbecfd0e1f2031425364758697a8b9cadbecfd0e1f20314253600;

    function setUp() public { r = new Rostered(); }

    function posSlot(uint256 setBase, uint32 v) internal pure returns (bytes32) {
        return keccak256(abi.encode(uint256(v), setBase + 4));
    }

    function entry(uint32 id) internal pure returns (uint256) {
        return uint256(keccak256(abi.encode(uint256(id), uint256(ROOT) + 5)));
    }

    function test_global_offset0() public {
        assertFalse(r.isGlobal(7));
        vm.store(address(r), posSlot(uint256(ROOT), 7), bytes32(uint256(1)));
        assertTrue(r.isGlobal(7));
        assertFalse(r.isGlobal(8));
        // a value in `_values` (not `_positions`) does not count
        vm.store(address(r), bytes32(uint256(ROOT) + 3), bytes32(uint256(8)));
        assertFalse(r.isGlobal(8));
    }

    function test_group_offsets() public {
        uint256 e = entry(3);
        vm.store(address(r), posSlot(e + 1, 9), bytes32(uint256(2)));
        assertTrue(r.isMember(3, 9));
        assertFalse(r.isBanned(3, 9));
        assertFalse(r.isMember(4, 9));
        vm.store(address(r), posSlot(e + 6, 9), bytes32(uint256(5)));
        assertTrue(r.isBanned(3, 9));
        // the packed head (owner, created) is not a set
        vm.store(address(r), bytes32(e), bytes32(type(uint256).max));
        assertFalse(r.isMember(3, 10));
    }

    function test_calldata_width() public {
        (bool ok,) = address(r).staticcall(abi.encodeWithSelector(Rostered.isGlobal.selector, uint256(1) << 32));
        assertFalse(ok);
    }
}
