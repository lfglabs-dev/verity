// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// On the legacy pipeline solc cleans the receiver `x` of an attached call `x.f()` to the
// parameter's type, and panics on an enum word that names no member. Via-IR does neither
// between equal types. The other arguments are never cleaned (#3354).
type Small is uint8;
enum Mode { Off, On, Auto }
contract ReceiverPeer {}

library ReceiverLib {
    function raw8(uint8 v) internal pure returns (uint256 r) { assembly { r := v } }
    function raw16(uint16 v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawInt8(int8 v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawBool(bool v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawAddress(address v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawPeer(ReceiverPeer v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawBytes4(bytes4 v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawSmall(Small v) internal pure returns (uint256 r) { assembly { r := v } }
    function rawMode(Mode v) internal pure returns (uint256 r) { assembly { r := v } }
    function unreadMode(Mode) internal pure returns (uint256) { return 7; }
    function pair8(uint8 v, uint8 w) internal pure returns (uint256 r) { assembly { r := add(mul(v, 0x100000000), w) } }
}

contract AttachedReceivers {
    using ReceiverLib for uint8;
    using ReceiverLib for uint16;
    using ReceiverLib for int8;
    using ReceiverLib for bool;
    using ReceiverLib for address;
    using ReceiverLib for address payable;
    using ReceiverLib for ReceiverPeer;
    using ReceiverLib for bytes4;
    using ReceiverLib for Small;
    using ReceiverLib for Mode;

    struct Entry { Mode mode; uint8 tag; }
    Entry private stored;

    function dirty8(uint256 w) internal pure returns (uint8 x) { assembly { x := w } }
    function dirtyInt8(uint256 w) internal pure returns (int8 x) { assembly { x := w } }
    function dirtyBool(uint256 w) internal pure returns (bool x) { assembly { x := w } }
    function dirtyAddress(uint256 w) internal pure returns (address x) { assembly { x := w } }
    function dirtyPayable(uint256 w) internal pure returns (address payable x) { assembly { x := w } }
    function dirtyPeer(uint256 w) internal pure returns (ReceiverPeer x) { assembly { x := w } }
    function dirtyBytes4(uint256 w) internal pure returns (bytes4 x) { assembly { x := w } }
    function dirtySmall(uint256 w) internal pure returns (Small x) { assembly { x := w } }

    /// Unchecked arithmetic, a type bound and a conditional, then the sum as an ordinary argument.
    function sums(bool f, uint8 a, uint8 b) external pure
        returns (uint256, uint256, uint256, uint256, uint256)
    {
        unchecked {
            return ((a + b).raw8(), (type(uint8).max + a).raw8(), (f ? a + b : b).raw8(),
                (a + b).raw16(), ReceiverLib.raw8(a + b));
        }
    }

    /// Words made dirty in assembly.
    function words(uint256 w) external pure
        returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256)
    {
        return (dirty8(w).raw8(), dirtyInt8(w).rawInt8(), dirtyBool(w).rawBool(), dirtyAddress(w).rawAddress(),
            dirtyPeer(w).rawPeer(), dirtyBytes4(w).rawBytes4(), dirtySmall(w).rawSmall());
    }

    /// Converted receivers, a receiver beside a dirty argument, ordinary arguments.
    function shapes(uint256 w, uint256 z) external pure
        returns (uint256, uint256, uint256, uint256)
    {
        return (dirty8(w).raw16(), dirtyPayable(w).rawAddress(), dirty8(w).pair8(dirty8(z)),
            ReceiverLib.rawBool(dirtyBool(w)));
    }

    /// An enum receiver, read and unread. Initializing a local from a corrupt slot does not
    /// check the member; the campaign fills the slot with 0xff.
    function modes(bool read) external view returns (uint256) {
        Mode m = stored.mode;
        return read ? m.rawMode() : m.unreadMode();
    }

    function members(Mode m, bool f) external pure returns (uint256, uint256) {
        return (m.rawMode(), (f ? Mode.Auto : m).rawMode());
    }
}
