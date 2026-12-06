// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Root `S[] calldata` / `S[] memory` parameters whose element struct has a
// `bytes` or `string` field (#2841): an array of dynamic structs has one head
// offset per element, relative to the array data, and a tail per element.
// Calldata elements and their `bytes` fields are checked lazily at the access
// (solc's `access_calldata_tail`), memory arrays are copied eagerly at entry.
contract SequenceFixture {
    enum Kind { None, Static, Dynamic }

    struct Node {
        uint16 parent;
        Kind kind;
        bytes payload;
    }

    struct Rec {
        uint256 tag;
        bytes body;
    }

    struct Label {
        string name;
        uint64 weight;
    }

    uint256 private stored;
    bytes private storedPayload;

    function count(Node[] calldata nodes) external returns (uint256) {
        stored = nodes.length;
        return nodes.length;
    }

    function countMemory(Node[] memory nodes) external returns (uint256) {
        stored = nodes.length + 1;
        return nodes.length;
    }

    function nodeAt(Node[] calldata nodes, uint256 i) external pure returns (bytes32) {
        uint256 parent = nodes[i].parent;
        uint256 tag = uint256(nodes[i].kind);
        uint256 size = nodes[i].payload.length;
        bytes32 h = keccak256(nodes[i].payload);
        return keccak256(abi.encodePacked(parent, tag, size, h));
    }

    function nodeAtMemory(Node[] memory nodes, uint256 i) external pure returns (bytes32) {
        uint256 parent = nodes[i].parent;
        uint256 tag = uint256(nodes[i].kind);
        uint256 size = nodes[i].payload.length;
        bytes32 h = keccak256(nodes[i].payload);
        return keccak256(abi.encodePacked(parent, tag, size, h));
    }

    // A `bytes` field returned, re-encoded, indexed and written to storage.
    function payloadAt(Node[] calldata nodes, uint256 i) external pure returns (bytes memory) {
        return nodes[i].payload;
    }

    function payloadAtMemory(Node[] memory nodes, uint256 i) external pure returns (bytes memory) {
        return nodes[i].payload;
    }

    function encodedAt(Node[] calldata nodes, uint256 i) external pure returns (bytes32) {
        return keccak256(abi.encode(nodes[i].payload, i));
    }

    function byteAt(Node[] calldata nodes, uint256 i, uint256 j) external pure returns (bytes1) {
        return nodes[i].payload[j];
    }

    function storePayload(Node[] calldata nodes, uint256 i) external {
        storedPayload = nodes[i].payload;
    }

    // A bytes-member memory struct (#2985) built from a memory element's field
    // shares the element's buffer, as in solc.
    function recordFromMemory(Node[] memory nodes, uint256 i) external pure returns (bytes32) {
        Rec memory r = Rec(nodes[i].parent, nodes[i].payload);
        return keccak256(abi.encodePacked(r.tag, r.body));
    }

    function storedPayloadHash() external view returns (bytes32) {
        return keccak256(storedPayload);
    }

    function digestAll(Node[] calldata nodes) external returns (bytes32 acc) {
        for (uint256 i = 0; i < nodes.length; i++) {
            uint256 parent = nodes[i].parent;
            bytes32 h = keccak256(nodes[i].payload);
            acc = keccak256(abi.encodePacked(acc, parent, h));
        }
        stored = uint256(acc);
    }

    function digestAllMemory(Node[] memory nodes) external returns (bytes32 acc) {
        for (uint256 i = 0; i < nodes.length; i++) {
            uint256 parent = nodes[i].parent;
            bytes32 h = keccak256(nodes[i].payload);
            acc = keccak256(abi.encodePacked(acc, parent, h));
        }
        stored = uint256(acc);
    }

    // `string` fields are decoded (and validated) but not read.
    function weights(Label[] calldata labels) external pure returns (uint256 total) {
        for (uint256 i = 0; i < labels.length; i++) {
            total += labels[i].weight;
        }
    }

    function weightsMemory(Label[] memory labels) external pure returns (uint256 total) {
        for (uint256 i = 0; i < labels.length; i++) {
            total += labels[i].weight;
        }
    }

    // The array behind scalar and `bytes` head words.
    function afterHead(uint256 a, bytes calldata b, Node[] calldata nodes) external pure returns (uint256) {
        if (nodes.length == 0) return a + b.length;
        return a + b.length + nodes[nodes.length - 1].payload.length;
    }

    function change(uint256 x) external {
        stored = x;
    }

    function fail() external pure {
        revert("fail");
    }

    function read() external view returns (uint256) {
        return stored;
    }

    // An element bound to an `S calldata` local (#3048): the same reads as `nodeAt`
    // through the local, so the element head and `bytes` tail checks happen at the
    // binding and at each field access exactly as solc does.
    function nodeAtLocal(Node[] calldata nodes, uint256 i) external pure returns (bytes32) {
        Node calldata node = nodes[i];
        uint256 parent = node.parent;
        uint256 tag = uint256(node.kind);
        uint256 size = node.payload.length;
        bytes32 h = keccak256(node.payload);
        return keccak256(abi.encodePacked(parent, tag, size, h));
    }
}
