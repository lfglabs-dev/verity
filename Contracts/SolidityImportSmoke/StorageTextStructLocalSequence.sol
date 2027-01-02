// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// What a memory copy of a storage struct with `string` or `bytes` members is used for: a memory
/// local read, returned, aliased, passed to a helper, encoded, emitted or changed after the copy, a
/// result of a helper, an arm of a conditional, and an element of a memory array.
contract StorageTextStructLocalFixture {
    struct Meta {
        string name;
        string website;
    }

    struct Keeper {
        address sender;
        address signer;
        bytes key;
    }

    struct Record {
        uint64 stamp;
        bool live;
        string label;
        int40 delta;
        bytes data;
        uint256 total;
    }

    struct Layout {
        uint256 head;
        mapping(uint256 => Meta) metas;
    }

    mapping(uint256 => Record) private records; // 0
    mapping(uint256 => Meta) private metas; // 1
    Keeper[] private keepers; // 2
    mapping(uint256 => Keeper) private custody; // 3
    uint256 private head; // 4

    event Stored(uint256 indexed k, Keeper keeper);
    event Described(Meta meta, uint256 k);
    event Noted(bytes data);

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := 0x1000
        }
    }

    // Locals.

    /// The local keeps the values read before the later writes.
    function kept(uint256 k) external returns (Meta memory) {
        Meta memory m = metas[k];
        metas[k].name = "rewritten after the copy, in the long form";
        delete metas[k].website;
        return m;
    }

    function members(uint256 k) external view returns (uint256, uint256, bytes32, int40, bool) {
        Record memory r = records[k];
        return (r.total, bytes(r.label).length + 1000 * r.data.length, keccak256(bytes(r.label)), r.delta, r.live);
    }

    function dynamicMember(uint256 i) external view returns (bytes memory) {
        Keeper memory k = keepers[i];
        return k.key;
    }

    function encoded(uint256 k) external view returns (bytes memory) {
        Record memory r = records[k];
        return abi.encode(r, k);
    }

    function aliased(uint256 k) external view returns (Meta memory) {
        Meta memory m = metas[k];
        Meta memory other = m;
        return other;
    }

    function changedScalar(uint256 i) external view returns (Keeper memory) {
        Keeper memory m = keepers[i];
        m.signer = address(uint160(i));
        return m;
    }

    function changedBytes(uint256 i, bytes calldata key) external view returns (Keeper memory) {
        Keeper memory m = keepers[i];
        m.key = key;
        return m;
    }

    function reassigned(uint256 i, uint256 k) external view returns (Keeper memory) {
        Keeper memory m = keepers[i];
        m = custody[k];
        m.signer = address(uint160(k));
        return m;
    }

    function lengths(uint256 n) external view returns (uint256 total) {
        for (uint256 i = 0; i < n; i++) {
            Meta memory m = metas[i];
            total = total * 128 + bytes(m.name).length;
        }
    }

    function firstLong(uint256 from, uint256 to) external view returns (Meta memory) {
        for (uint256 i = from; i < to; i++) {
            if (bytes(metas[i].name).length > 31) {
                return metas[i];
            }
        }
        return metas[to];
    }

    /// The copy of a struct whose bytes were written, and memory used, in the same call.
    function afterWrite(uint256 k, bytes calldata data) external returns (Meta memory) {
        emit Noted(data);
        metas[k].website = "written by the function that returns the struct";
        return metas[k];
    }

    // Helpers and conditionals.

    function named(uint256 k) external view returns (Keeper memory out) {
        if (k > 1) {
            out = custody[k];
        }
    }

    function _find(uint256 k) private view returns (Keeper memory) {
        return custody[k];
    }

    function found(uint256 k) external view returns (Keeper memory) {
        return _find(k);
    }

    function _pair(uint256 k) private view returns (Keeper memory keeper, uint256 quotient) {
        keeper = custody[k];
        quotient = 100 / k;
    }

    function paired(uint256 k) external view returns (uint256) {
        (Keeper memory m, uint256 quotient) = _pair(k);
        return m.key.length * 1000 + quotient;
    }

    function either(bool first, uint256 i, uint256 k) external view returns (Keeper memory) {
        return first ? keepers[i] : custody[k];
    }

    function eitherMemory(bool stored, uint256 k, bytes calldata key) external view returns (bytes memory) {
        Keeper memory m = Keeper(msg.sender, address(1), key);
        return abi.encode(stored ? custody[k] : m);
    }

    function _measure(Keeper memory m, uint256 x) private pure returns (uint256) {
        return m.key.length + 1000 * x;
    }

    function measured(uint256 i, uint256 d) external view returns (uint256) {
        Keeper memory m = keepers[i];
        return _measure(m, 100 / d);
    }

    /// The conversion of the first argument precedes the division.
    function measuredEither(bool stored, uint256 k, uint256 d) external view returns (uint256) {
        Keeper memory m;
        return _measure(stored ? custody[k] : m, 100 / d);
    }

    function echo(Meta memory m) external pure returns (Meta memory) {
        return m;
    }

    // Events.

    function emitKeeper(uint256 k) external {
        Keeper memory m = custody[k];
        emit Stored(k, m);
    }

    function emitMeta(uint256 k) external {
        Meta memory m = metas[k];
        emit Described(m, k);
    }

    // Elements of a memory array, with and without assembly in the same function.

    function list(uint256 from, uint256 n) external view returns (Meta[] memory out) {
        out = new Meta[](n);
        for (uint256 i = 0; i < n; i++) {
            out[i] = metas[from + i];
        }
    }

    function listNamespaced(uint256 from, uint256 n) external view returns (Meta[] memory out) {
        Layout storage $ = _layout();
        out = new Meta[](n);
        for (uint256 i = 0; i < n; i++) {
            out[i] = $.metas[from + i];
        }
    }

    // Elements of a storage array as storage structs.

    function moved(uint256 i, uint256 k, bytes calldata key) external returns (Keeper memory) {
        custody[k] = keepers[i];
        keepers[i].key = key;
        keepers[i + 1] = custody[k + 1];
        return keepers[i];
    }

    function dropped(uint256 i) external returns (uint256) {
        delete keepers[i];
        return keepers.length + keepers[i].key.length;
    }

    function change(uint256 x) external returns (uint256) {
        head = x;
        return x;
    }

    function fail() external pure {
        revert();
    }

    function read() external view returns (uint256) {
        return head;
    }
}
