// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

enum Level { Low, Mid, High }

struct Entry {
    uint32 id;
    uint16 kind;
    bytes payload;
}

// A receiver converted to `memory`: before the arguments under via-IR, after them on legacy.
library EntryArrays {
    function weigh(Entry[] memory self, uint256 factor) internal pure returns (uint256) {
        return self.length * 1000 + factor;
    }
}

// `S[] calldata` converted to `S[] memory`, for a static `S` and for one with `bytes` / `string`
// members, as an argument of an internal function. The copy decodes every element, unlike the
// lazy calldata reads.
contract StructArrayMemoryCopyFixture {
    using EntryArrays for Entry[];

    struct Cell {
        uint32 id;
        address owner;
        bool live;
        int24 delta;
        bytes4 tag;
        Level level;
        uint256 stake;
    }

    struct Pair {
        uint64 id;
        uint256 stake;
    }

    struct Node {
        address signer;
        string host;
        int32 party;
        bytes cert;
        string prefix;
    }

    struct Bundle {
        uint8 kind;
        Pair[] pairs;
        Entry[] entries;
    }

    uint256 private stored;
    mapping(uint32 => bytes32) private digests;

    // An allocation after the copy, filled: it must not overlap anything the copy allocated.
    function _fill(uint256 n) private pure returns (uint256) {
        uint256[] memory words = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            words[i] = type(uint256).max;
        }
        return words.length;
    }

    function _cells(Cell[] memory cells) private pure returns (bytes32 h) {
        for (uint256 i = 0; i < cells.length; i++) {
            h = keccak256(abi.encode(h, cells[i].id, cells[i].owner, cells[i].live, cells[i].delta,
                cells[i].tag, uint8(cells[i].level), cells[i].stake));
        }
    }

    function _entries(Entry[] memory entries) private pure returns (bytes32 h) {
        for (uint256 i = 0; i < entries.length; i++) {
            bytes32 p = keccak256(entries[i].payload);
            h = keccak256(abi.encode(h, entries[i].id, entries[i].kind, p));
        }
    }

    function cellsDigest(Cell[] calldata cells) external pure returns (bytes32) {
        return _cells(cells);
    }

    function entriesDigest(Entry[] calldata entries) external pure returns (bytes32) {
        return _entries(entries);
    }

    function _cellsKept(Cell[] memory cells) private pure returns (bytes32, uint256) {
        uint256 n = _fill(9);
        bytes32 h = _cells(cells);
        return (h, n * 1000 + cells.length);
    }

    function cellsKept(Cell[] calldata cells) external pure returns (bytes32, uint256) {
        return _cellsKept(cells);
    }

    function _entriesKept(Entry[] memory entries) private pure returns (bytes32, uint256) {
        uint256 n = _fill(9);
        bytes32 h;
        for (uint256 i = 0; i < entries.length; i++) {
            bytes32 p = keccak256(entries[i].payload);
            h = keccak256(abi.encode(h, entries[i].id, entries[i].kind, p));
        }
        return (h, n * 1000 + entries.length);
    }

    function entriesKept(Entry[] calldata entries) external pure returns (bytes32, uint256) {
        return _entriesKept(entries);
    }

    function _nodesKept(Node[] memory nodes) private pure returns (bytes32, uint256) {
        uint256 n = _fill(9);
        bytes32 h;
        for (uint256 i = 0; i < nodes.length; i++) {
            bytes32 cert = keccak256(nodes[i].cert);
            h = keccak256(abi.encode(h, nodes[i].signer, nodes[i].party, cert));
        }
        return (h, n * 1000 + nodes.length);
    }

    function nodesKept(Node[] calldata nodes) external pure returns (bytes32, uint256) {
        return _nodesKept(nodes);
    }

    // The same calldata value bound twice is copied twice; a write reaches one element of one copy.
    function _overwrite(Pair[] memory a, Pair[] memory b, uint256 v) private pure returns (uint256) {
        a[0].stake = v;
        return a[0].stake ^ (a[1].stake << 1) ^ (b[0].stake << 2) ^ (b[1].stake << 3);
    }

    function copiesAreDistinct(Pair[] calldata pairs, uint256 v) external pure returns (uint256) {
        return _overwrite(pairs, pairs, v);
    }

    // The conversion beside arguments that can fail (`Panic(0x12)`): legacy converts at the
    // argument's position, via-IR after every argument.
    function _between(uint256 x, Entry[] memory entries, uint256 y) private pure returns (uint256) {
        return x * 1000000 + entries.length * 1000 + y;
    }

    function entriesBetween(uint256 x, Entry[] calldata entries, uint256 y) external pure returns (uint256) {
        return _between(1000 / x, entries, 1000 / y);
    }

    function _betweenPairs(Pair[] memory pairs, uint256 y, Entry[] memory entries, uint256 z)
        private pure returns (uint256)
    {
        return pairs.length * 1000000 + y * 1000 + entries.length * 100 + z;
    }

    function bothBetween(Pair[] calldata pairs, uint256 y, Entry[] calldata entries, uint256 z)
        external pure returns (uint256)
    {
        return _betweenPairs(pairs, 1000 / y, entries, 1000 / z);
    }

    function receiver(Entry[] calldata entries, uint256 x) external pure returns (uint256) {
        return entries.weigh(1000 / x);
    }

    // Arrays inside another calldata struct: solc checks the tail when it reads the member, with a
    // signed bound that admits an empty array past the end of calldata. The conversion rejects
    // such a value under via-IR; legacy copies it for a static struct.
    function _pairs(Pair[] memory pairs) private pure returns (uint256 sum) {
        sum = pairs.length;
        for (uint256 i = 0; i < pairs.length; i++) {
            unchecked {
                sum = sum * 31 + pairs[i].id + pairs[i].stake;
            }
        }
    }

    function memberPairs(Bundle calldata bundle) external pure returns (uint256) {
        return _pairs(bundle.pairs);
    }

    function memberEntries(Bundle calldata bundle) external pure returns (bytes32) {
        return _entries(bundle.entries);
    }

    function memberBetween(uint256 x, Bundle calldata bundle, uint256 y) external pure returns (uint256) {
        return _between(1000 / x, bundle.entries, 1000 / y);
    }

    function _store(Entry[] memory entries) private {
        for (uint256 i = 0; i < entries.length; i++) {
            digests[entries[i].id] = keccak256(entries[i].payload);
        }
        stored = entries.length;
    }

    function store(Entry[] calldata entries) external {
        _store(entries);
    }

    function digest(uint32 id) external view returns (bytes32) {
        return digests[id];
    }

    // The parameter is a variable of its own: rebinding it leaves the caller's value alone.
    function _rebind(Pair[] memory pairs) private pure returns (uint256) {
        uint256 before = pairs.length;
        pairs = new Pair[](3);
        pairs[2].stake = 5;
        return before * 100 + pairs.length * 10 + pairs[2].stake;
    }

    function rebind(Pair[] calldata pairs) external pure returns (uint256) {
        return _rebind(pairs) * 100 + pairs.length;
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
