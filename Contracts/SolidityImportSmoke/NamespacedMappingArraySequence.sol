// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Mapping members of an ERC-7201 namespaced storage struct whose values are dynamic storage
/// arrays: one and two keys (uint256, bytes32, address, uint8, int16 and bool keys), packed and
/// struct elements, `push`, `pop`, element reads and writes, `delete`, copies to memory, whole
/// array returns, a storage pointer taken before its key changes, and `.length` of an array
/// whose element type is outside the slice (its length is written through a second struct type
/// laid over the same namespace).
contract SequenceFixture {
    struct Pair {
        uint128 amount;
        uint64 stamp;
        bool live;
    }

    struct Node {
        address owner;
        string label;
    }

    /// @custom:storage-location erc7201:fixture.storage.MappingArrays
    struct Layout {
        uint64 head;
        uint64 tail;
        mapping(uint256 => address[]) members;
        mapping(uint256 => mapping(bytes32 => address[])) voters;
        mapping(address => uint16[]) marks;
        mapping(bytes32 => Pair[]) pairs;
        mapping(uint256 => Node[]) nodes;
        mapping(uint8 => mapping(int16 => uint256[])) grid;
        mapping(bool => bytes32[]) tags;
        uint128 counter;
        bool flag;
    }

    /// The same namespace with `nodes` (word 6) seen as `mapping(uint256 => address[])`.
    struct Shadow {
        uint256[6] gap;
        mapping(uint256 => address[]) nodes;
    }

    // keccak256(abi.encode(uint256(keccak256("fixture.storage.MappingArrays")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant LOCATION = 0xdf883a964ce7c74028a3bf57b2ab87d874c98f706727f356af25898adc90ed00;

    event Changed(uint256 selector, uint256 value);

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    function _shadow() private pure returns (Shadow storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    function _id(uint256 k) private pure returns (uint256) {
        if (k == 0) return 1;
        if (k == 1) return 2;
        return 1 << 255;
    }

    function _digest(uint256 k) private pure returns (bytes32) {
        if (k == 0) return bytes32(0);
        if (k == 1) return bytes32(uint256(1));
        return bytes32(uint256(2));
    }

    function change(uint256 x) external returns (uint256) {
        Layout storage $ = _layout();
        uint256 c = x % 10;
        uint256 k = (x / 10) % 3;
        uint256 v = x / 30;
        uint256 id = _id(k);
        bytes32 d = _digest((k + v) % 3);
        uint256 out;
        if (c == 0) {
            $.members[id].push(address(uint160(0x100 + v)));
            out = $.members[id].length;
        } else if (c == 1) {
            $.voters[id][d].push(msg.sender);
            $.voters[id][d].push(address(uint160(v)));
            out = $.voters[id][d].length * 1000 + $.voters[id][_digest(k)].length;
        } else if (c == 2) {
            address who = address(uint160(0x1000 + k));
            $.marks[who].push(uint16(v));
            $.marks[who].push(uint16(v >> 16));
            out = $.marks[who].length + uint256($.marks[who][$.marks[who].length - 1]);
        } else if (c == 3) {
            $.pairs[d].push();
            Pair storage p = $.pairs[d][$.pairs[d].length - 1];
            p.amount = uint128(v);
            p.stamp = uint64(x);
            p.live = v % 2 == 1;
            out = $.pairs[d].length;
        } else if (c == 4) {
            // Out of bounds past the length: Panic(0x32).
            out = uint160($.members[id][v % 4]);
            $.members[id][v % 4] = address(uint160(x));
        } else if (c == 5) {
            // Empty array: Panic(0x31).
            $.voters[id][d].pop();
            out = $.voters[id][d].length;
        } else if (c == 6) {
            if (v % 2 == 0) {
                delete $.marks[address(uint160(0x1000 + k))];
            } else {
                delete $.voters[id][d];
            }
            out = $.marks[address(uint160(0x1000 + k))].length + $.voters[id][d].length;
        } else if (c == 7) {
            _shadow().nodes[id].push(address(uint160(v)));
            out = $.nodes[id].length;
        } else if (c == 8) {
            // The pointer keeps the slot of the key it was taken with.
            uint256 i = id;
            address[] storage s = $.members[i];
            i = _id((k + 1) % 3);
            s.push(address(uint160(x)));
            $.grid[uint8(x >> 4)][int16(int256(x))].push(x);
            $.tags[v % 2 == 1].push(bytes32(x));
            out = s.length * 1000 + $.members[i].length;
        } else {
            address[] memory copy = $.voters[id][d];
            out = copy.length;
            if (copy.length > 0) out += uint160(copy[copy.length - 1]);
        }
        $.counter += 1;
        emit Changed(c, out);
        return out;
    }

    function fail() external {
        Layout storage $ = _layout();
        $.members[1].push(address(0xdead));
        $.voters[2][bytes32(0)].push(address(0xbeef));
        $.marks[address(0x1000)].push(7);
        _shadow().nodes[1].push(address(0xfeed));
        revert("mapping array rollback");
    }

    function membersOf(uint256 id) external view returns (address[] memory) {
        return _layout().members[id];
    }

    function votersOf(uint256 id, bytes32 d) external view returns (address[] memory) {
        return _layout().voters[id][d];
    }

    function marksOf(address who) external view returns (uint16[] memory) {
        return _layout().marks[who];
    }

    function nodeCount(uint256 id) external view returns (uint256) {
        return _layout().nodes[id].length;
    }

    function read() external view returns (uint256) {
        Layout storage $ = _layout();
        uint256 acc = $.counter;
        unchecked {
            for (uint256 k = 0; k < 3; k++) {
                uint256 id = _id(k);
                address[] storage m = $.members[id];
                acc = acc * 31 + m.length + $.nodes[id].length * 7;
                for (uint256 i = 0; i < 16; i++) {
                    if (i < m.length) acc = acc * 31 + uint160(m[i]);
                }
                for (uint256 j = 0; j < 3; j++) {
                    address[] storage w = $.voters[id][_digest(j)];
                    acc = acc * 31 + w.length;
                    for (uint256 i = 0; i < 16; i++) {
                        if (i < w.length) acc = acc * 31 + uint160(w[i]);
                    }
                }
                uint16[] storage marks = $.marks[address(uint160(0x1000 + k))];
                acc = acc * 31 + marks.length;
                for (uint256 i = 0; i < 16; i++) {
                    if (i < marks.length) acc = acc * 31 + marks[i];
                }
                Pair[] storage ps = $.pairs[_digest(k)];
                acc = acc * 31 + ps.length;
                for (uint256 i = 0; i < 16; i++) {
                    if (i < ps.length) acc = acc * 31 + ps[i].amount + ps[i].stamp * 3 + (ps[i].live ? 5 : 0);
                }
            }
            acc = acc * 31 + $.tags[true].length * 7 + $.tags[false].length;
        }
        return acc;
    }
}
