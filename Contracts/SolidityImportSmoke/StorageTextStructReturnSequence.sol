// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// Storage structs with `string` and `bytes` members returned from an external function: a state
/// variable, mapping values behind one to three keys, elements of a storage array, and members of a
/// namespaced (ERC-7201) struct. The copy reads the members in declaration order into fresh memory
/// and the result is the ABI encoding of that copy. `poke` leaves any word in any slot, so a header
/// can be invalid, a short value can have dirty tail bytes and an enum can be out of range.
contract StorageTextStructReturnFixture {
    enum Kind {
        None,
        Plain,
        Other
    }

    type Id is uint64;

    /// Only `string` members.
    struct Meta {
        string name;
        string website;
    }

    /// Only `bytes` beside scalars.
    struct Keeper {
        address sender;
        address signer;
        bytes key;
    }

    /// Packed scalars of every kind before, between and after the dynamic members.
    struct Record {
        uint64 stamp;
        address owner;
        bool live;
        string label;
        int40 delta;
        Kind kind;
        bytes4 tag;
        Id id;
        bytes data;
        uint256 total;
    }

    /// @custom:storage-location erc7201:fixture.storage.TextStruct
    struct Layout {
        uint256 head;
        Meta meta;
        mapping(address => Keeper) keepers;
        Record[] records;
        mapping(uint256 => mapping(address => Meta)) pairs;
        mapping(uint256 => mapping(uint256 => mapping(uint256 => Keeper))) deep;
        uint256 tail;
    }

    // keccak256(abi.encode(uint256(keccak256("fixture.storage.TextStruct")) - 1)) & ~bytes32(uint256(0xff))
    bytes32 private constant LOCATION = 0x6ed8705f7f9db61e1904740d1a395af156a46b027f75ef56c13c2f5803b3fd00;

    Record private record; // slots 0 to 4
    Meta private meta; // 5, 6
    mapping(uint256 => Record) private byId; // 7
    mapping(address => mapping(uint256 => Meta)) private byPair; // 8
    Keeper[] private keepers; // 9

    event Noted(uint256 a, bytes32 b, bytes data);

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    function poke(uint256 slot, uint256 word) external {
        assembly {
            sstore(slot, word)
        }
    }

    // State variables and mappings.

    function getRecord() external view returns (Record memory) {
        return record;
    }

    function getMeta() external view returns (Meta memory) {
        return meta;
    }

    function getById(uint256 k) external view returns (Record memory) {
        return byId[k];
    }

    function getByPair(address a, uint256 k) external view returns (Meta memory) {
        return byPair[a][k];
    }

    function getKeeperAt(uint256 i) external view returns (Keeper memory) {
        return (keepers[i]);
    }

    // Members of the namespaced struct.

    function getMetaN() external view returns (Meta memory) {
        Layout storage $ = _layout();
        return $.meta;
    }

    function getKeeperN(address a) external view virtual returns (Keeper memory) {
        Layout storage $ = _layout();
        return $.keepers[a];
    }

    function getRecordN(uint256 i) external view returns (Record memory) {
        return _layout().records[i];
    }

    function getPairN(uint256 k, address a) external view returns (Meta memory) {
        return _layout().pairs[k][a];
    }

    function getDeepN(uint256 a, uint256 b, uint256 c) external view returns (Keeper memory) {
        Layout storage $ = _layout();
        return $.deep[a][b][c];
    }

    function viaPointer(uint256 i) external view returns (Record memory) {
        Record storage p = _layout().records[i];
        return p;
    }

    // Memory in use, and storage written, before the copy.

    function afterEvent(uint256 i, bytes calldata data) external returns (Record memory) {
        emit Noted(i, keccak256(data), data);
        _layout().tail = i;
        return _layout().records[i];
    }

    /// The key panics before any member is read.
    function dividedKey(uint256 a, uint256 b) external view returns (Record memory) {
        return byId[a / b];
    }

    function choose(uint256 x) external view returns (Meta memory) {
        if (x == 0) {
            return meta;
        } else if (x == 1) {
            return _layout().meta;
        }
        return byPair[msg.sender][x];
    }

    // Writers.

    function setRecord(uint256 k, string calldata label, bytes calldata data, uint256 v) external {
        Record storage r = byId[k];
        r.stamp = uint64(v);
        r.owner = msg.sender;
        r.live = v % 2 == 1;
        r.label = label;
        r.delta = -int40(int256(v % 1000));
        r.kind = Kind(v % 3);
        r.tag = bytes4(0xa1b2c3d4);
        r.id = Id.wrap(uint64(v + 1));
        r.data = data;
        r.total = v;
    }

    function setMetas(address a, uint256 k, string calldata name, string calldata website) external {
        meta.name = name;
        meta.website = website;
        byPair[a][k].name = website;
        byPair[a][k].website = name;
        Layout storage $ = _layout();
        $.meta.name = name;
        $.meta.website = website;
        $.pairs[k][a].name = name;
        $.pairs[k][a].website = website;
    }

    function setKeepers(address a, uint256 k, bytes calldata key) external {
        Layout storage $ = _layout();
        $.keepers[a].sender = msg.sender;
        $.keepers[a].signer = a;
        $.keepers[a].key = key;
        $.deep[k][k + 1][k + 2].signer = a;
        $.deep[k][k + 1][k + 2].key = key;
    }

    function change(uint256 x) external returns (uint256) {
        _layout().head = x;
        return x;
    }

    function fail() external pure {
        revert();
    }

    function read() external view returns (uint256) {
        return _layout().head;
    }
}
