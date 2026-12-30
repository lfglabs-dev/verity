// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

type Serial is uint40;

enum Mode { Idle, Active, Closed }

// Static struct parameters beside dynamic ones, in both locations and every order.
// A static struct is inline in the root head, one word per member; a dynamic struct
// is one offset word. solc validates a `memory` struct when it decodes the arguments,
// in parameter order, and a `calldata` struct's members where they are read.
contract MixedStructParamsFixture {
    struct Fee {
        uint256 native_;
        uint256 token;
    }

    struct Route {
        uint32 eid;
        address to;
        bool live;
        int24 delta;
    }

    // `bytesN`, `enum` and user-defined value type members take the schema lowering.
    struct Tagged {
        bytes4 tag;
        Mode mode;
        Serial serial;
    }

    struct Send {
        uint32 eid;
        bytes32 to;
        bytes options;
    }

    struct Item {
        address who;
        uint96 amount;
    }

    struct Batch {
        address owner;
        uint16[] ids;
        Item[] items;
    }

    struct Outer {
        uint8 kind;
        Send inner;
    }

    uint256 private stored;

    function dynamicFirst(Send calldata s, Fee calldata fee) external pure returns (uint256) {
        return uint256(s.eid) + fee.native_ * 3 + fee.token * 7 + s.options.length;
    }

    function staticFirst(Route calldata r, Send calldata s) external pure returns (bytes32) {
        bytes32 h = keccak256(s.options);
        return keccak256(abi.encode(r.eid, r.to, r.live, r.delta, s.eid, s.to, h));
    }

    // Only one member of each struct is read: dirty unread calldata members are accepted.
    function readsOneMember(Route calldata r, Send calldata s) external pure returns (uint256) {
        return uint256(r.eid) + uint256(s.to);
    }

    // The second struct is read first.
    function readsBackwards(Tagged calldata t, Batch calldata b) external pure returns (bytes32) {
        address owner = b.owner;
        uint256 count = b.items.length;
        bytes4 tag = t.tag;
        uint8 mode = uint8(t.mode);
        return keccak256(abi.encode(owner, count, tag, mode, Serial.unwrap(t.serial)));
    }

    function memoryDynamicFirst(Batch memory b, Route memory r) external pure returns (bytes32) {
        uint256 sum = b.ids.length;
        for (uint256 i = 0; i < b.items.length; i++) {
            sum += b.items[i].amount;
        }
        return keccak256(abi.encode(b.owner, sum, r.eid, r.to, r.live, r.delta));
    }

    function memoryStaticFirst(Route memory r, Batch memory b) external pure returns (bytes32) {
        uint256 sum = b.ids.length;
        for (uint256 i = 0; i < b.items.length; i++) {
            sum += b.items[i].amount;
        }
        return keccak256(abi.encode(b.owner, sum, r.eid, r.to, r.live, r.delta));
    }

    function staticCalldataDynamicMemory(Route calldata r, Send memory s) external pure returns (bytes32) {
        bytes32 h = keccak256(s.options);
        return keccak256(abi.encode(s.eid, s.to, h, r.eid, r.to, r.live, r.delta));
    }

    function staticMemoryDynamicCalldata(Send calldata s, Tagged memory t) external pure returns (bytes32) {
        bytes32 h = keccak256(s.options);
        return keccak256(abi.encode(s.eid, s.to, h, t.tag, uint8(t.mode), Serial.unwrap(t.serial)));
    }

    function between(Route memory r, Send calldata s, Tagged memory t) external pure returns (bytes32) {
        bytes32 h = keccak256(s.options);
        return keccak256(abi.encode(r.eid, r.to, r.live, r.delta, h, t.tag, uint8(t.mode), Serial.unwrap(t.serial)));
    }

    function several(
        Tagged calldata t,
        Send memory s,
        Route memory r,
        Outer calldata o,
        uint8 last
    ) external pure returns (bytes32) {
        bytes32 h = keccak256(s.options);
        bytes32 k = keccak256(o.inner.options);
        return keccak256(abi.encode(h, k, r.to, r.delta, o.kind, o.inner.eid, t.tag, uint8(t.mode), last));
    }

    function besideOthers(
        uint8 head,
        Fee memory fee,
        bytes calldata data,
        Send calldata s,
        uint16[] memory ids,
        string memory label
    ) external pure returns (bytes32) {
        bytes32 h = keccak256(data);
        bytes32 k = keccak256(bytes(label));
        return keccak256(abi.encode(head, fee.native_, fee.token, h, s.eid, ids.length, k));
    }

    function besideArrays(
        Tagged memory t,
        Item[] memory items,
        uint16[2] memory pair,
        Route calldata r,
        uint64[] calldata xs
    ) external pure returns (bytes32) {
        uint256 sum = xs.length;
        for (uint256 i = 0; i < items.length; i++) {
            sum += items[i].amount;
        }
        return keccak256(abi.encode(t.tag, uint8(t.mode), sum, pair[0], pair[1], r.eid, r.delta));
    }

    // No hash or helper call: the static struct is read in place from its head words.
    function inPlaceDynamicFirst(Batch memory b, Route memory r) external pure returns (uint256) {
        return b.ids.length + b.items.length + uint256(r.eid) + (r.live ? 1000 : 0);
    }

    function inPlaceStaticFirst(Route memory r, Batch memory b) external pure returns (uint256) {
        return b.ids.length + b.items.length + uint256(r.eid) + (r.live ? 1000 : 0);
    }

    // Two static structs before the array: its length is decoded after both allocations.
    function inPlaceBeforeArray(
        Route memory r,
        Fee memory fee,
        uint16[] memory ids,
        Send calldata s
    ) external pure returns (uint256) {
        return uint256(r.eid) + fee.token + ids.length + uint256(s.eid);
    }

    function inPlaceBeforeBytes(Route memory r, bytes memory data) external pure returns (uint256) {
        return uint256(r.eid) + data.length;
    }

    function _weigh(Route memory r, bytes memory options) private pure returns (uint256) {
        return uint256(r.eid) + options.length + (r.live ? 1000 : 0);
    }

    function toHelper(Send memory s, Route memory r) external returns (uint256) {
        uint256 v = _weigh(r, s.options);
        stored = v;
        return v;
    }

    function change(uint256 x) external returns (uint256) {
        stored = x;
        return stored;
    }

    function fail() external pure {
        revert();
    }

    function read() external view returns (uint256) {
        return stored;
    }
}
