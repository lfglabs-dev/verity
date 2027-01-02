// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

struct LedgerRecord { uint128 count; uint256 accumulator; uint256 checkpoint; }

library LedgerKeyLib {
    function packedPartial(address a, int24 l, int24 h, bytes32 s) internal pure returns (bytes32 d) {
        assembly ("memory-safe") {
            let b := mload(0x40)
            mstore(add(b, 38), s) mstore(add(b, 6), h) mstore(add(b, 3), l) mstore(b, a)
            d := keccak256(add(b, 12), 58) mstore(add(b, 64), 0)
        }
    }
    function packedFull(address a, int24 l, int24 h, bytes32 s) internal pure returns (bytes32 d) {
        assembly ("memory-safe") {
            let b := mload(0x40)
            mstore(add(b, 38), s) mstore(add(b, 6), h) mstore(add(b, 3), l) mstore(b, a)
            d := keccak256(add(b, 12), 58) mstore(b, 0) mstore(add(b, 32), 0) mstore(add(b, 64), 0)
        }
    }
    function locate(mapping(bytes32 => LedgerRecord) storage self, address a, int24 l, int24 h, bytes32 s)
        internal view returns (LedgerRecord storage row) { row = self[packedPartial(a, l, h, s)]; }
}

contract SequenceFixture {
    using LedgerKeyLib for mapping(bytes32 => LedgerRecord);
    struct Bucket {
        uint256 beforeWord;
        mapping(bytes32 => LedgerRecord) records;
        mapping(bytes32 => uint128) tags;
        mapping(uint256 => mapping(bytes32 => uint256)) grid;
        uint256 afterWord;
    }
    struct Spaced { uint256 header; mapping(bytes32 => LedgerRecord) items; }
    uint256 private outerBefore;
    Bucket private bucket;
    uint256 private outerAfter;
    mapping(bytes32 => Bucket) private keyed;
    bytes32 private activeBucket;
    uint256 private stepCount;
    bytes32 private lastDigest;

    event RecordUpdated(uint8 indexed kind, uint256 value);
    error RejectedUpdate(uint128 count);

    function _locate(address a, int24 l, int24 h, bytes32 s) internal view returns (LedgerRecord storage) {
        return bucket.records[LedgerKeyLib.packedFull(a, l, h, s)];
    }
    function _spaced() private pure returns (Spaced storage $) { assembly { $.slot := 0x7a00 } }
    function _writeKeyed(bytes32 id, address a, int24 l, int24 h, bytes32 s, uint128 v) internal {
        keyed[id].records[LedgerKeyLib.packedPartial(a, l, h, s)].count = v;
        lastDigest = bytes32(uint256(keyed[id].records[LedgerKeyLib.packedFull(a, l, h, s)].count));
    }
    function _bounds(uint256 n) internal pure returns (int24, int24) {
        uint256 m = n % 4;
        if (m == 0) return (-887220, 887220);
        if (m == 1) return (-1, 0);
        if (m == 2) return (-8388608, 8388607);
        return (120, 240);
    }
    function _bumpTag() internal returns (uint128) { stepCount += 1; return uint128(stepCount * 7); }

    function change(uint256 x) external {
        uint256 c = x % 9; uint256 n = x / 9;
        (int24 l, int24 h) = _bounds(n);
        bytes32 s = bytes32(n + 1);
        uint128 amt = uint128((n % 1000) + 1);
        if (c == 0) {
            LedgerRecord storage r = bucket.records[LedgerKeyLib.packedPartial(msg.sender, l, h, s)];
            r.count = amt; r.accumulator = x; r.checkpoint = stepCount + 3;
            emit RecordUpdated(0, r.accumulator); lastDigest = bytes32(uint256(r.count));
        } else if (c == 1) {
            LedgerRecord storage r = _locate(msg.sender, l, h, s);
            r.count += amt; emit RecordUpdated(1, r.count); lastDigest = bytes32(uint256(r.count));
        } else if (c == 2) {
            LedgerRecord storage r = bucket.records.locate(msg.sender, l, h, s);
            r.checkpoint = x + 11; emit RecordUpdated(2, r.checkpoint); lastDigest = bytes32(r.checkpoint);
        } else if (c == 3) {
            bytes32 id = bytes32((n % 3) + 1); activeBucket = id;
            _writeKeyed(bytes32((n % 3) + 1), msg.sender, l, h, s, amt);
            keyed[id].records.locate(msg.sender, l, h, s).accumulator = uint256(amt) * 2;
        } else if (c == 4) {
            bucket.tags[LedgerKeyLib.packedPartial(msg.sender, l, h, s)] = amt;
            bucket.tags[LedgerKeyLib.packedPartial(msg.sender, l, h, s)] += 5;
            lastDigest = bytes32(uint256(bucket.tags[LedgerKeyLib.packedFull(msg.sender, l, h, s)]++));
        } else if (c == 5) {
            bucket.grid[1][LedgerKeyLib.packedFull(msg.sender, l, h, s)] = x + 29;
            bucket.grid[x][LedgerKeyLib.packedPartial(msg.sender, l, h, s)] = x + 31;
            lastDigest = bytes32(bucket.grid[1][LedgerKeyLib.packedPartial(msg.sender, l, h, s)]);
        } else if (c == 6) {
            keyed[activeBucket].records[LedgerKeyLib.packedFull(msg.sender, l, h, s)].checkpoint = x;
            bucket.tags[LedgerKeyLib.packedPartial(msg.sender, l, h, s)] = _bumpTag();
            lastDigest = bytes32(keyed[activeBucket].records[LedgerKeyLib.packedPartial(msg.sender, l, h, s)].checkpoint);
        } else if (c == 7) {
            _spaced().items[LedgerKeyLib.packedPartial(msg.sender, l, h, s)].count = amt;
            _spaced().items[LedgerKeyLib.packedFull(msg.sender, l, h, s)].accumulator += x;
            uint128 cur = _spaced().items[LedgerKeyLib.packedPartial(msg.sender, l, h, s)].count;
            emit RecordUpdated(7, cur);
            lastDigest = bytes32(_spaced().items[LedgerKeyLib.packedFull(msg.sender, l, h, s)].accumulator);
        } else {
            bytes memory live = abi.encode(n, uint256(0x5a));
            uint128 cur = bucket.records[LedgerKeyLib.packedPartial(msg.sender, l, h, s)].count;
            lastDigest = keccak256(abi.encode(live, cur));
            if (n % 2 == 1) delete bucket.records[LedgerKeyLib.packedFull(msg.sender, l, h, s)];
        }
        stepCount += 1;
    }

    function fail() external {
        bucket.records[LedgerKeyLib.packedPartial(msg.sender, -1, 0, bytes32(uint256(1)))].count = 99;
        emit RecordUpdated(9, 99); revert RejectedUpdate(99);
    }
    function read() external view returns (uint256, bytes32, uint128) {
        return (stepCount, lastDigest,
            bucket.records[LedgerKeyLib.packedPartial(msg.sender, -887220, 887220, bytes32(uint256(1)))].count);
    }
}

interface IPeekOracle {
    function who() external view returns (address);
    function slot() external view returns (bytes32);
}

contract StructMappingMemoryKeyRejections {
    struct Cfg { uint256 a; }
    struct Bucket { mapping(bytes32 => LedgerRecord) records; mapping(uint256 => uint256) counts; }
    Bucket private bucket;
    mapping(bytes32 => Bucket) private keyed;
    mapping(uint256 => Bucket) private numKeyed;
    uint256 private nonce;
    bytes32 private curSlot;

    function _statefulKey(address a) internal returns (bytes32) {
        nonce += 1; curSlot = bytes32(nonce); return LedgerKeyLib.packedPartial(a, 0, 1, curSlot);
    }
    function _bumpSlot() internal returns (bytes32) { nonce += 1; return bytes32(nonce); }
    function _bumpCfg(Cfg memory c) internal pure returns (uint256) { c.a += 1; return c.a; }

    function rejAssignInner(uint256 k) external returns (uint256) { return numKeyed[k].counts[k++]; }
    function rejWritableLocalOuter(uint256 k, address a) external view returns (uint128) {
        uint256 i = k; i += 1; return numKeyed[i].records[LedgerKeyLib.packedPartial(a, 0, 1, 0)].count;
    }
    function rejReassignedPtr(bool flip, address a) external view returns (uint128) {
        Bucket storage ptr = numKeyed[0]; if (flip) ptr = numKeyed[1];
        return ptr.records[LedgerKeyLib.packedPartial(a, 0, 1, 0)].count;
    }
    function rejMemStructOuter(uint256 k) external view returns (uint256) {
        Cfg memory c = Cfg(k); return numKeyed[c.a].counts[_bumpCfg(c)];
    }
    function rejMemAllocOuter(uint256 k, address a) external view returns (uint128) {
        return keyed[keccak256(abi.encode(k))].records[LedgerKeyLib.packedPartial(a, 0, 1, 0)].count;
    }
    function rejStatefulInner(address a) external returns (uint128) {
        return keyed[curSlot].records[_statefulKey(a)].count;
    }
    function rejInterfaceInner(address o) external view returns (uint128) {
        return bucket.records[LedgerKeyLib.packedPartial(IPeekOracle(o).who(), 0, 1, 0)].count;
    }
    function rejAssignOuter(uint256 k, address a) external returns (uint128) {
        return numKeyed[k++].records[LedgerKeyLib.packedPartial(a, 0, 1, 0)].count;
    }
    function rejStatefulOuter(address a) external returns (uint128) {
        return keyed[_bumpSlot()].records[LedgerKeyLib.packedPartial(a, 0, 1, 0)].count;
    }
    function rejInterfaceOuter(address o, address a) external view returns (uint128) {
        return keyed[IPeekOracle(o).slot()].records[LedgerKeyLib.packedPartial(a, 0, 1, 0)].count;
    }
}
