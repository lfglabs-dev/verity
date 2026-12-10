// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34;
import "forge-std/Test.sol";
import "../Contracts/SolidityImportSmoke/SolAstCert/Keyed.sol";

/// What solc produces for `Keyed.sol`, against which the direct checker's `bytes32`-keyed set,
/// narrowing-cast mapping key, two-value tuple return, and zero-literal parameter cleanup rules
/// are compared. Run under via-IR (default profile) and legacy codegen (`FOUNDRY_VIA_IR=false`).
contract SolAstKeyedTest is Test {
    Keyed private k;
    bytes32 private constant ROOT =
        0x4a5b6c7d8e9fa0b1c2d3e4f5061728394a5b6c7d8e9fa0b1c2d3e4f506172800;

    function setUp() public {
        k = new Keyed();
    }

    function test_bytes32_set_membership() public {
        address alice = address(0x1234567890AbcdEF1234567890aBcdef12345678);
        assertFalse(k.isEnabled(alice));
        bytes32 slot = keccak256(abi.encode(bytes32(uint256(uint160(alice))), uint256(ROOT) + 1));
        vm.store(address(k), slot, bytes32(uint256(1)));
        assertTrue(k.isEnabled(alice));
    }

    function test_pairOf_narrow_and_tuple() public {
        address bob = address(0xBEEF);
        bytes32 outer = keccak256(abi.encode(uint256(7), uint256(ROOT) + 2));
        bytes32 entry = keccak256(abi.encode(uint256(uint160(bob)), outer));
        uint256 packed = (uint256(0x2222) << 16) | uint256(0x1111);
        vm.store(address(k), entry, bytes32(packed));
        (uint16 a, uint16 b) = k.pairOf(7, bob);
        assertEq(a, 0x1111);
        assertEq(b, 0x2222);

        vm.expectRevert();
        k.pairOf(uint256(type(uint32).max) + 1, bob);
    }

    function test_clearNote_writes_zero_and_emits() public {
        address owner = address(0xCAFE);
        bytes32 outer = keccak256(abi.encode(uint256(uint160(owner)), uint256(ROOT) + 3));
        bytes32 slot = keccak256(abi.encode(uint256(uint160(address(this))), outer));
        vm.store(address(k), slot, bytes32(uint256(99)));
        vm.expectEmit(true, true, false, true, address(k));
        emit Keyed.NoteSet(owner, address(this), 0);
        k.clearNote(owner);
        assertEq(uint256(vm.load(address(k), slot)), 0);
    }

    function test_hasTag_keccak_key() public {
        address alice = address(0x1234567890AbcdEF1234567890aBcdef12345678);
        assertFalse(k.hasTag(42, alice));
        bytes32 tagKey = keccak256(abi.encode(uint256(42), alice));
        bytes32 slot = keccak256(abi.encode(tagKey, uint256(ROOT) + 4));
        vm.store(address(k), slot, bytes32(uint256(1)));
        assertTrue(k.hasTag(42, alice));
    }

    function test_clearTag_clean_bool_slot() public {
        address alice = address(0x1234567890AbcdEF1234567890aBcdef12345678);
        bytes32 tagKey = keccak256(abi.encode(uint256(7), alice));
        bytes32 slot = keccak256(abi.encode(tagKey, uint256(ROOT) + 4));
        vm.store(address(k), slot, bytes32(uint256(1)));
        assertTrue(k.hasTag(7, alice));
        k.clearTag(7, alice);
        assertFalse(k.hasTag(7, alice));
    }

    function test_version_const_string() public view {
        assertEq(k.version(), "1.0.0");
    }
}
