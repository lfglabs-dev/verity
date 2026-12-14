// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// A calldata struct whose member is an array of structs with `address`, `enum`, narrow unsigned and
// `bytes` members, ABI-encoded whole: as an `abi.encode` argument (alone, between static and
// dynamic arguments, beside a second such array, through a nested calldata struct) and as a typed
// external call argument (a statement, inside `try {} catch {}`, through an internal helper, with
// named arguments). The same struct decoded from a memory `bytes` buffer with `abi.decode` and
// encoded again. The callees are real contracts that record every call (its size and its first
// four words) and answer with one configured reply, or revert with it. Malformed calldata (offsets
// out of range or backwards, dirty addresses, out-of-range enums and narrow integers, truncated
// payloads, lengths that lie) reaches the encoder's and the decoder's checks.

enum Mode {
    Plain,
    Strict,
    Lenient
}

struct Entry {
    address account;
    Mode mode;
    uint96 amount;
    bytes data;
}

struct Batch {
    uint256 nonce;
    Entry[] entries;
    address owner;
    bytes memo;
}

struct Envelope {
    uint256 tag;
    Batch batch;
}

interface ISink {
    function take(Entry[] calldata entries) external;
    function takeAround(uint256 nonce, Entry[] calldata entries, address owner, bytes calldata memo) external;
}

contract StructArrayBytesArgFixture {
    ISink private sink;
    uint256 private taken;
    uint256 private refused;

    function setSink(address target) external {
        sink = ISink(target);
    }

    // `abi.encode` of the member alone, between static and dynamic members, and beside a second one.
    function encodeEntries(Batch calldata batch) external pure returns (bytes memory) {
        return abi.encode(batch.entries);
    }

    function encodeAround(Batch calldata batch) external pure returns (bytes memory) {
        return abi.encode(batch.nonce, batch.entries, batch.owner, batch.memo);
    }

    function encodePair(Batch calldata first, Batch calldata second) external pure returns (bytes memory) {
        return abi.encode(first.entries, second.nonce, second.entries);
    }

    function encodeNested(Envelope calldata envelope) external pure returns (bytes memory) {
        return abi.encode(envelope.tag, envelope.batch.entries);
    }

    function digestEntries(Batch calldata batch) external pure returns (bytes32) {
        return keccak256(abi.encode(batch.entries));
    }

    function countEntries(Batch calldata batch) external pure returns (uint256) {
        return batch.entries.length;
    }

    function countNested(Envelope calldata envelope) external pure returns (uint256) {
        return envelope.batch.entries.length;
    }

    // Typed external calls.
    function submit(Batch calldata batch) external {
        sink.take(batch.entries);
        taken += 1;
    }

    function submitAround(Batch calldata batch) external {
        sink.takeAround({nonce: batch.nonce, entries: batch.entries, owner: batch.owner, memo: batch.memo});
        taken += batch.entries.length;
    }

    function trySubmit(Batch calldata batch) external returns (bool) {
        try sink.take(batch.entries) {
            taken += 1;
            return true;
        } catch {
            refused += 1;
            return false;
        }
    }

    function submitNested(Envelope calldata envelope) external {
        sink.takeAround(envelope.tag, envelope.batch.entries, envelope.batch.owner, envelope.batch.memo);
    }

    function _forward(Batch calldata batch) internal {
        sink.take(batch.entries);
    }

    function submitVia(Batch calldata batch) external {
        _forward(batch);
        taken += 2;
    }

    // The struct decoded from a memory buffer, then read and encoded again.
    function decodeEncode(bytes memory payload) external pure returns (bytes memory) {
        Batch memory batch = abi.decode(payload, (Batch));
        return abi.encode(batch.entries);
    }

    function decodeAround(bytes memory payload) external pure returns (bytes memory) {
        Batch memory batch = abi.decode(payload, (Batch));
        return abi.encode(batch.nonce, batch.entries, batch.owner, batch.memo);
    }

    function decodeCount(bytes memory payload) external pure returns (uint256) {
        Batch memory batch = abi.decode(payload, (Batch));
        return batch.entries.length * 1000 + batch.memo.length;
    }

    function decodeSubmit(bytes memory payload) external {
        Batch memory batch = abi.decode(payload, (Batch));
        sink.take(batch.entries);
        taken += batch.entries.length;
    }

    function read() external view returns (address, uint256, uint256) {
        return (address(sink), taken, refused);
    }
}

// Shapes next to the admitted ones that keep their located rejections.
contract StructArrayBytesArgUnsupported {
    ISink private sink;

    function _copy(Batch memory batch) internal {
        sink.take(batch.entries);
    }

    function viaMemory(Batch calldata batch) external {
        _copy(batch);
    }

    function memoryParam(Batch memory batch) external pure returns (uint256) {
        return batch.nonce;
    }

    function element(Batch calldata batch) external pure returns (uint256) {
        return batch.entries[0].amount;
    }

    function elementData(Batch calldata batch) external pure returns (uint256) {
        return batch.entries[0].data.length;
    }

    function encodeWhole(Batch calldata batch) external pure returns (bytes32) {
        return keccak256(abi.encode(batch));
    }

    function decodeCalldata(bytes calldata payload) external pure returns (uint256) {
        Batch memory batch = abi.decode(payload, (Batch));
        return batch.entries.length;
    }

    function returnWhole(bytes memory payload) external pure returns (Batch memory) {
        return abi.decode(payload, (Batch));
    }

    function beside(Batch calldata batch) external returns (bytes memory) {
        return abi.encode(batch.entries, _bump());
    }

    uint256 private counter;

    function _bump() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    function _touch(Batch memory batch) internal pure returns (uint256) {
        batch.nonce += 1;
        return batch.nonce;
    }

    function memoryBeside(bytes memory payload) external pure returns (bytes memory) {
        Batch memory batch = abi.decode(payload, (Batch));
        return abi.encode(batch.entries, _touch(batch));
    }

    function stringEntries(Roster calldata roster) external pure returns (bytes memory) {
        return abi.encode(roster.names);
    }
}

// Elements with a `string` member: encoded like `bytes`, but outside this slice.
struct Named {
    address account;
    string label;
}

struct Roster {
    uint256 nonce;
    Named[] names;
}
