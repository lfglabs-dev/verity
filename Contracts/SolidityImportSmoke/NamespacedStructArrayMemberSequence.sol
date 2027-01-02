// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Members of an ERC-7201 namespaced storage struct whose type is only partly modelled, next to
/// members that are: `Item[]` with `string` and `bytes` members of `Item` (length and elements,
/// no `push`, `pop` or whole-array operation), `uint8[][]` and `Node[]` (length only), and
/// `string[2]`, `mapping(...)[2]`, `Group[2]` and function-typed members (never accessed). Each
/// stands before, between or after packed members, one struct deeper or in a mapping value, and
/// every slot holds a value of its own, so a neighbour placed one slot off changes another word.
/// Array lengths are set through a second struct type laid over the same namespace.
/// The members from `deep` on are arrays whose size follows from their dimensions alone, with a
/// user-defined type in a mapping key, a mapping value or a function signature, a constant length,
/// or an element type that contains the array.
contract SequenceFixture {
    type Id is uint256;
    uint256 private constant SIZE = 4;

    struct Item {
        uint256 id;
        address owner;
        uint64 stamp;
        string name;
        bytes data;
        uint128 weight;
    }

    struct Node {
        uint256 value;
        Node[] kids;
        mapping(uint256 => Node) byKey;
    }

    struct Group {
        uint256 n;
        Item[] items;
        uint128 low;
        uint128 high;
    }

    /// @custom:storage-location erc7201:fixture.storage.StructArrayMember
    struct Layout {
        Item[] first;
        uint64 a;
        uint64 b;
        Item[] middle;
        uint128 c;
        Group nested;
        uint256 d;
        mapping(uint256 => Group) groups;
        Group[2] pair;
        uint256 e;
        string[2] texts;
        uint32 f;
        function(uint256) external hook;
        uint16 g;
        function(uint256) internal inner;
        uint16 h;
        uint8[][] grid;
        mapping(uint256 => uint256)[2] maps;
        uint256 i;
        Node[] nodes;
        uint8 j;
        Item[] last;
        mapping(Id => bool)[2][3][4][5][6] deep;
        uint128 k;
        function(Id) internal[5][3] hooks;
        uint128 l;
        mapping(Id => uint256)[2] byId;
        uint64 m;
        mapping(uint256 => Id)[2] ids;
        uint64 n;
        function(Id) external[SIZE * 2 - 1] calls;
        uint64 o;
        Node[][2] forest;
        uint256 p;
    }

    /// The same namespace as plain words.
    struct GroupWords {
        uint256 n;
        uint256 items;
        uint256 tail;
    }

    struct Words {
        uint256[8] head;
        mapping(uint256 => GroupWords) groups;
        uint256[18] rest;
    }

    // keccak256(abi.encode(uint256(keccak256("fixture.storage.StructArrayMember")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant LOCATION = 0xe2a688f195aeabd87a815be0459455999f1df76b2158e500ab2942ae70414b00;

    event Changed(uint256 selector, uint256 value);

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    function _words() private pure returns (Words storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    /// Lengths 0, 31 (longest short form), 32 (shortest long form) and 70.
    function _make(uint256 v) private pure returns (bytes memory) {
        uint256 w = v * 0x0101010101010101010101010101010101010101010101010101010101010101 + 1;
        uint256 n = v % 4;
        if (n == 0) return "";
        if (n == 1) return abi.encodePacked(uint248(w));
        if (n == 2) return abi.encodePacked(w);
        return abi.encodePacked(w, w ^ 7, uint48(w));
    }

    /// Scalars around the members, in every word that holds one.
    function _scalars(uint256 v) private returns (uint256) {
        Layout storage $ = _layout();
        $.a = uint64(v + 1);
        $.b = uint64(v + 2);
        $.c = uint128(v + 3);
        $.d = v + 4;
        $.e = v + 5;
        $.f = uint32(v + 6);
        $.g = uint16(v + 7);
        $.h = uint16(v + 8);
        $.i = v + 9;
        $.j = uint8(v + 10);
        _far(v);
        return uint256($.a) + $.d;
    }

    /// Scalars after each array of `deep` and later.
    function _far(uint256 v) private {
        Layout storage $ = _layout();
        $.k = uint128(v + 40);
        $.l = uint128(v + 41);
        $.m = uint64(v + 42);
        $.n = uint64(v + 43);
        $.o += uint64(v + 44);
        $.p = v + 45;
    }

    function _nested(uint256 k, uint256 v) private returns (uint256) {
        Layout storage $ = _layout();
        $.nested.n = v + 11;
        $.nested.low = uint128(v + 12);
        $.nested.high = uint128(v + 13);
        Group storage q = $.groups[k];
        q.n = v + 14;
        q.low += uint128(v + 15);
        $.groups[k].high = uint128(v + 16);
        return q.items.length * 1000 + $.nested.items.length * 10 + $.groups[k].n;
    }

    /// Lengths of the arrays, through the overlay: words 0, 2, 5, 20, 24 and 26 are theirs
    /// (`rest` starts at word 9).
    function _lengths(uint256 k, uint256 v) private returns (uint256) {
        Words storage w = _words();
        w.head[0] = k + 1;
        w.head[2] = v % 4;
        w.head[5] = k + 2;
        w.groups[k].items = v % 3;
        w.rest[11] = v + 31;
        w.rest[15] = v + 32;
        w.rest[17] = v + 33;
        Layout storage $ = _layout();
        return $.first.length + 10 * $.middle.length + 100 * $.nested.items.length;
    }

    /// Element members; an index past the length is `Panic(0x32)`.
    function _element(uint256 k, uint256 v) private returns (uint256) {
        Layout storage $ = _layout();
        $.first[k].id = v;
        $.first[k].owner = address(uint160(v + 21));
        $.first[k].stamp = uint64(v + 22);
        $.first[k].weight += uint128(v + 23);
        $.first[k].name = string(_make(v));
        $.middle[k].data = _make(v + 1);
        $.nested.items[k].id += v;
        return $.first[k].id + $.middle[k].data.length + bytes($.first[k].name).length * 100;
    }

    function _copies(uint256 k, uint256 v) private returns (uint256) {
        Layout storage $ = _layout();
        // Storage to storage; the same element when both indices agree.
        $.first[k] = $.first[v % 3];
        Item storage p = $.first[k];
        p.stamp += 1;
        string memory text = p.name;
        bytes memory data = $.middle[v % 3].data;
        return p.id ^ uint256(keccak256(bytes(text))) ^ uint256(keccak256(data)) ^ p.weight;
    }

    function change(uint256 x) external returns (uint256) {
        uint256 c = x % 8;
        uint256 k = (x / 8) % 3;
        uint256 v;
        unchecked {
            v = (x / 24) % 200;
        }
        uint256 out;
        if (c == 0) out = _lengths(k, v);
        else if (c == 1) out = _scalars(v);
        else if (c == 2) out = _nested(k, v);
        else if (c == 3) out = _element(k, v);
        else if (c == 4) out = _copies(k, v);
        else if (c == 5) {
            delete _layout().first[k];
            delete _layout().a;
            delete _layout().h;
            _layout().e++;
        } else if (c == 6) {
            out = _tail();
        } else {
            _layout().g -= uint16(v % 16);
            _layout().groups[k].items[v % 3].data = _make(v);
            out = _layout().groups[k].items[v % 3].data.length;
        }
        emit Changed(c, out);
        return out;
    }

    function _tail() private view returns (uint256) {
        Layout storage $ = _layout();
        return $.grid.length + $.nodes.length * 3 + $.last.length * 5 + $.first.length * 7;
    }

    function fail() external {
        Layout storage $ = _layout();
        $.d = 1;
        $.nested.high = 2;
        revert("struct array member rollback");
    }

    function read() external view returns (uint256) {
        Layout storage $ = _layout();
        uint256 acc = uint256($.a) + uint256($.b) * 3 + uint256($.c) * 5 + $.d * 7;
        acc = acc * 31 + $.e + uint256($.f) * 3 + uint256($.g) * 5 + uint256($.h) * 7;
        acc = acc * 31 + $.i + uint256($.j) * 3 + $.nested.n * 5 + uint256($.nested.low) * 7;
        acc = acc * 31 + $.k + uint256($.l) * 3 + uint256($.m) * 5 + uint256($.n) * 7;
        acc = acc * 31 + $.o + $.p * 3;
        return acc * 31 + $.nested.high + $.groups[1].high + _tail();
    }
}
