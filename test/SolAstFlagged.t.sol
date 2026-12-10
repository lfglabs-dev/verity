// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34;
import "forge-std/Test.sol";
import "../Contracts/SolidityImportSmoke/SolAstCert/Flagged.sol";

/// What solc produces for `Flagged.sol`, against which the direct checker's enum, key and
/// layout rules are compared: an enum constant selects a bit (`Kind.First` bit 0,
/// `Kind.Fourth` bit 3); the `uint32`-keyed entry sits at `keccak(group . root)`, its `bits`
/// mapping five slots further (after the packed header word and the four-word array); a missing
/// owner reverts with `Missing(id)`; out-of-range `uint32` arguments are rejected by the ABI
/// decoder. Run under via-IR (default profile) and legacy codegen (`FOUNDRY_VIA_IR=false`).
contract SolAstFlaggedTest is Test {
    Flagged f;
    bytes32 constant ROOT = 0x5b2e1d0c9f8e7d6c5b4a3f2e1d0c9b8a7f6e5d4c3b2a1f0e9d8c7b6a5f4e3d00;

    function setUp() public { f = new Flagged(); }

    function bitsSlot(uint32 group, uint32 id) internal pure returns (bytes32) {
        uint256 entry = uint256(keccak256(abi.encode(uint256(group), ROOT)));
        return keccak256(abi.encode(uint256(id), entry + 5));
    }

    function test_enum_bits() public {
        vm.store(address(f), bitsSlot(7, 9), bytes32(uint256(1)));
        assertTrue(f.hasFirst(7, 9));
        assertFalse(f.hasFourth(7, 9));
        vm.store(address(f), bitsSlot(7, 9), bytes32(uint256(8)));
        assertFalse(f.hasFirst(7, 9));
        assertTrue(f.hasFourth(7, 9));
        assertFalse(f.hasFirst(7, 10));
    }

    function test_owner() public {
        vm.expectRevert(abi.encodeWithSelector(Flagged.Missing.selector, uint256(3)));
        f.ownerOf(3);
        bytes32 slot = keccak256(abi.encode(uint256(3), uint256(ROOT) + 1));
        vm.store(address(f), slot, bytes32(uint256(uint160(address(0xBEEF)))));
        assertEq(f.ownerOf(3), address(0xBEEF));
    }

    function test_uint32_range() public {
        (bool ok,) = address(f).call(abi.encodeWithSelector(Flagged.hasFirst.selector,
            uint256(2) ** 32, uint256(0)));
        assertFalse(ok);
    }
}
