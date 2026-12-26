// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Generic packed storage fixture: fixed-bytes mapping keys and events, plus fixed-size
/// arrays of structs embedded directly and inside mapped storage structs.
contract FixedBytesStructRegistryFixture {
    struct Entry {
        address target;
        uint96 stamp;
    }

    struct Registry {
        uint8 count;
        address first;
        uint80 meta;
        uint8 stamp;
        Entry[10] entries;
    }

    struct Account {
        uint256 nonce;
        uint256 flags;
    }

    error TooMany();

    mapping(bytes19 => Account) internal accounts;
    Registry internal primary;
    mapping(uint256 => Registry) internal shards;
    address public lastTouched;

    event Tagged(bytes19 indexed prefix, address indexed who, bytes4 kind, string note);

    function setAccount(bytes19 prefix, uint256 nonce) external {
        accounts[prefix].nonce = nonce;
        accounts[prefix].flags = nonce + 1;
    }

    function getAccount(bytes19 prefix) external view returns (uint256, uint256) {
        Account storage a = accounts[prefix];
        return (a.nonce, a.flags);
    }

    function getAccountFlags(bytes19 prefix) external view returns (uint256) {
        return accounts[prefix].flags;
    }

    function tag(bytes19 prefix, address who, bytes4 kind) external {
        emit Tagged(prefix, who, kind, "ok");
    }

    function insert(Registry storage r, address target) internal returns (bool) {
        uint256 count = r.count;
        if (count == 0) {
            r.count = 1;
            r.first = target;
            r.stamp = 1;
            return true;
        }
        if (r.first == target) return false;
        for (uint256 i = 1; i < count; ++i) {
            if (r.entries[i].target == target) return false;
        }
        if (count >= 10) revert TooMany();
        r.entries[count].target = target;
        r.count = uint8(count + 1);
        return true;
    }

    function contains(Registry storage r, address target) internal view returns (bool) {
        uint256 count = r.count;
        if (count == 0) return false;
        if (r.first == target) return true;
        for (uint256 i = 1; i < count; ++i) {
            if (r.entries[i].target == target) return true;
        }
        return false;
    }

    function list(Registry storage r) internal view returns (address[] memory out) {
        uint256 n = r.count;
        out = new address[](n);
        if (n == 0) return out;
        out[0] = r.first;
        for (uint256 i = 1; i < n; ++i) {
            out[i] = r.entries[i].target;
        }
    }

    function touch(address who) internal {
        lastTouched = who;
    }

    function clearAll(Registry storage r, function(address) internal cb) internal {
        uint256 n = r.count;
        address first = r.first;
        uint80 meta = r.meta;
        if (n == 0) return;
        r.count = 0;
        r.first = address(0);
        r.meta = meta;
        r.stamp = 1;
        cb(first);
        for (uint256 i = 1; i < n; ++i) {
            address target = r.entries[i].target;
            r.entries[i] = Entry({target: address(0), stamp: 1});
            cb(target);
        }
    }

    function registryInsert(address target) external returns (bool) {
        return insert(primary, target);
    }

    function registryContains(address target) external view returns (bool) {
        return contains(primary, target);
    }

    function registryList() external view returns (address[] memory) {
        return list(primary);
    }

    function registryClear() external {
        clearAll(primary, touch);
    }

    function seedRegistryStamps() external {
        for (uint256 i = 1; i < 10; ++i) {
            primary.entries[i].stamp = 7;
        }
    }

    function registryEntry(uint256 index) external view returns (address, uint96) {
        return (primary.entries[index].target, primary.entries[index].stamp);
    }

    function registryHeader() external view returns (uint80, uint8, uint8) {
        return (primary.meta, primary.stamp, primary.count);
    }

    function setRegistryHeader(uint80 meta, uint8 stamp) external {
        primary.meta = meta;
        primary.stamp = stamp;
    }

    function shardInsert(uint256 shard, address target) external returns (bool) {
        return insert(shards[shard], target);
    }

    function shardContains(uint256 shard, address target) external view returns (bool) {
        return contains(shards[shard], target);
    }

    function shardList(uint256 shard) external view returns (address[] memory) {
        return list(shards[shard]);
    }

    function shardClear(uint256 shard) external {
        clearAll(shards[shard], touch);
    }

    function shardEntry(uint256 shard, uint256 index) external view returns (address, uint96) {
        Registry storage r = shards[shard];
        return (r.entries[index].target, r.entries[index].stamp);
    }

    function shardReset(uint256 shard, uint256 index) external {
        Registry storage r = shards[shard];
        r.entries[index] = Entry({target: address(0), stamp: 1});
    }

    function shardHeader(uint256 shard) external view returns (uint80, uint8, uint8) {
        Registry storage r = shards[shard];
        return (r.meta, r.stamp, r.count);
    }

    function setShardHeader(uint256 shard, uint80 meta, uint8 stamp) external {
        Registry storage r = shards[shard];
        r.meta = meta;
        r.stamp = stamp;
    }
}
