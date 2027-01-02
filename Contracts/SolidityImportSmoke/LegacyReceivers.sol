// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

// solc 0.7.6 cleans the receiver `x` of an attached call `x.f()` to the parameter's type, even
// between equal types; the other arguments keep their dirty bits (#3354).
contract LegacyReceiverPeer {}

library LegacyReceiverLib {
    function raw8(uint8 v) internal pure returns (uint256 r) { assembly { r := v } }
    function raw16(uint16 v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawBool(bool v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawAddress(address v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawPayable(address payable v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawPeer(LegacyReceiverPeer v) internal pure returns (uint256 r) { assembly { r := v } }
    function pair8(uint8 v, uint8 w) internal pure returns (uint256 r) { assembly { r := add(mul(v, 0x100000000), w) } }
    function bumped8(uint8 v) internal pure returns (uint256 r) { v = v; assembly { r := v } }
    function unread(uint8) internal pure returns (uint256) { return 7; }
}

contract LegacyReceivers {
    using LegacyReceiverLib for uint8;
    using LegacyReceiverLib for uint16;
    using LegacyReceiverLib for bool;
    using LegacyReceiverLib for address;
    using LegacyReceiverLib for address payable;
    using LegacyReceiverLib for LegacyReceiverPeer;

    uint8 private pad;
    uint8 private small;

    function dirty8(uint256 w) internal pure returns (uint8 x) { assembly { x := w } }
    function dirty16(uint256 w) internal pure returns (uint16 x) { assembly { x := w } }
    function dirtyBool(uint256 w) internal pure returns (bool x) { assembly { x := w } }
    function dirtyAddress(uint256 w) internal pure returns (address x) { assembly { x := w } }
    function dirtyPayable(uint256 w) internal pure returns (address payable x) { assembly { x := w } }
    function dirtyPeer(uint256 w) internal pure returns (LegacyReceiverPeer x) { assembly { x := w } }

    /// A wrapping sum, a type bound, conditionals, and the same words as ordinary arguments.
    function sums(bool f, uint8 a, uint8 b) external pure
        returns (uint256, uint256, uint256, uint256, uint256)
    {
        uint8 kept = f ? a + b : b;
        return ((a + b).raw8(), (type(uint8).max + a).raw8(), (f ? a + b : b).raw8(), kept.raw8(),
            LegacyReceiverLib.raw8(a + b));
    }

    /// Words made dirty in assembly, for every admitted narrow type.
    function words(uint256 w) external pure
        returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256)
    {
        return (dirty8(w).raw8(), dirty16(w).raw16(), dirtyBool(w).rawBool(), dirtyAddress(w).rawAddress(),
            dirtyPayable(w).rawPayable(), dirtyPeer(w).rawPeer(), LegacyReceiverLib.rawBool(dirtyBool(w)));
    }

    /// Converted receivers, a receiver beside a dirty argument, a written and an unread parameter.
    function shapes(uint256 w, uint8 a, uint8 b) external pure
        returns (uint256, uint256, uint256, uint256, uint256, uint256)
    {
        uint8 x = dirty8(w);
        return ((a + b).raw16(), dirtyPayable(w).rawAddress(), (a + b).pair8(a * b), (a * b).bumped8(),
            x.unread(), (x = a + b).raw8());
    }

    /// Receivers that are already clean: storage, a type bound and a widened parameter.
    function clean(uint8 a) external view returns (uint256, uint256, uint256, uint256) {
        return (small.raw8(), type(uint8).max.raw8(), address(a).rawAddress(), (small + a).raw8());
    }
}
