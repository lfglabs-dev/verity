// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

library LegacyAssemblyHelpers {
    uint256 private constant C = 11;
    function constC() internal pure returns (uint256 r) { assembly { r := C } }
    function addressWord(address a) internal pure returns (uint256 r) { assembly { r := a } }
    function forwardedAddress(address a) internal pure returns (uint256) { return addressWord(a); }
    function uint8Word(uint8 v) internal pure returns (uint256 r) { assembly { r := v } }
    function boolWord(bool f) internal pure returns (uint256 r) { assembly { r := f } }
}

contract LegacyInlineAssembly {
    uint256 private stateSlot;
    uint256 private constant BAD_DIV = 10 / 2;
    bytes32 private constant SLOT_A = 0x11223344556677889900aabbccddeeff0011223344556677889900aabbccdde0;
    bytes32 private constant SLOT_B = 0x0000000000000000000000000000000000000000000000000000000000000007;
    function scalarReads(uint8 x, bool flag, address account) external pure returns (uint256, uint256, uint256, uint256, bytes32) {
        bytes32 digest;
        assembly { let ptr := mload(0x40) mstore(ptr, x) mstore(add(ptr, 0x20), flag) mstore(add(ptr, 0x40), account) digest := keccak256(ptr, 0x60) }
        return (LegacyAssemblyHelpers.uint8Word(x), LegacyAssemblyHelpers.boolWord(flag), LegacyAssemblyHelpers.addressWord(account), LegacyAssemblyHelpers.forwardedAddress(account), digest);
    }
    function payableAndRaw(address payable payee, address other) external pure returns (uint256, uint256, uint256) {
        uint256 rawFirst; assembly { rawFirst := calldataload(4) }
        return (LegacyAssemblyHelpers.addressWord(payee), LegacyAssemblyHelpers.addressWord(other), rawFirst);
    }
    function wordArithmetic(uint256 a, uint256 b, uint256 m) external pure returns (uint256 residue, uint256 ceiling, uint256 carry, bytes32 digest) {
        uint8 narrow; uint256 rawBumped; uint256 rawCast; address narrowed = address(a);
        assembly {
            residue := mulmod(a, b, m) ceiling := add(div(a, b), gt(mod(a, b), 0)) carry := lt(not(a), b)
            mstore(0x00, shl(8, a)) mstore(0x20, add(shr(8, b), mload(0x60)))
            digest := xor(keccak256(0x00, 0x40), xor(mload(0x00), mload(0x20)))
            narrow := a rawCast := narrowed
        }
        uint8 bumped = narrow + 1; assembly { rawBumped := bumped }
        carry = carry ^ rawBumped ^ uint256(narrow) ^ uint256(bumped) ^ rawCast;
    }
    function controlFlow(uint256 a, uint256 b) external pure returns (uint256 out) {
        assembly {
            switch and(a, 3) case 0 { out := addmod(a, b, 97) } case 1 { out := sdiv(a, b) } default { out := smod(a, b) }
            if iszero(b) { out := xor(out, 1) }
            for { let i := 0 } lt(i, 3) { i := add(i, 1) } { out := add(out, i) }
        }
    }
    function chainIdRead() external view returns (uint256 id) { assembly { id := chainid() } }
    function codeCheck(address account) external view returns (bool, uint256) { uint256 s; assembly { s := extcodesize(account) } return (s > 0, s); }
    function readSlotWord() external view returns (uint256 word) { assembly { word := sload(SLOT_A) } }
    function readStateSlot() external view returns (uint256 word) { assembly { word := sload(stateSlot.slot) } }
    function readBadDiv() external pure returns (uint256 r) { assembly { r := BAD_DIV } }
    function readSlotHelper() internal view returns (address target) { bytes32 slot = SLOT_B; assembly { target := sload(slot) } }
    function readSlotAddress() external view returns (address) { return readSlotHelper(); }
    function shadowParam(uint256 C) external pure returns (uint256 r, uint256 q) { q = LegacyAssemblyHelpers.constC(); assembly { r := C } }
    function shadowLocal(uint256 a) external pure returns (uint256 r, uint256 q) { uint256 C = a; q = LegacyAssemblyHelpers.constC(); assembly { r := C } }
    function keccakLengths(uint256 a, uint256 b) external pure returns (uint256 x, uint256 y) {
        assembly { let p := mload(0x40) mstore(p, a) mstore(add(p, 0x20), b) x := keccak256(p, 0x40) y := keccak256(p, 0x21) }
    }
}
