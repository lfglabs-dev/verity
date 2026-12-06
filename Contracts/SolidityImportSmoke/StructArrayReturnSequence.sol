// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// `S[] memory` root results (#3030): named and unnamed, flat structs and structs with
// `string`/`bytes` members whose elements are copied whole from storage, ABI-encoded on return.
contract StructArrayReturnFixture {
    struct Entry {
        address account;
        uint8 tag;
        string text;
        bytes data;
        uint64 tail;
    }
    struct Note {
        address account;
        string text;
    }
    struct Flat {
        address account;
        uint256 amount;
        bool flag;
    }
    mapping(uint256 => Entry) internal entries;
    mapping(uint256 => Note) internal notes;
    mapping(uint256 => Flat) internal flats;
    mapping(address => mapping(uint256 => Note)) internal inbox;
    Note internal pinned;
    struct MsgLink {
        uint256 previous;
        address account;
    }
    mapping(uint256 => MsgLink) internal msgLinks;

    function seedWord(uint256 slot, uint256 value) external {
        assembly { sstore(slot, value) }
    }

    function readWord(uint256 slot) external view returns (uint256 value) {
        assembly { value := sload(slot) }
    }

    function setEntry(uint256 k, string calldata text, bytes calldata data, uint64 tail) external {
        entries[k] = Entry(msg.sender, uint8(k), text, data, tail);
    }

    function setNote(uint256 k, string calldata text) external {
        notes[k] = Note(address(uint160(k + 1)), text);
    }

    function setFlat(uint256 k, uint256 amount, bool flag) external {
        flats[k] = Flat(address(uint160(k + 7)), amount, flag);
    }

    function setInbox(uint256 k, string calldata text) external {
        inbox[msg.sender][k] = Note(msg.sender, text);
    }

    function setPinned(string calldata text) external {
        pinned = Note(msg.sender, text);
    }

    // The issue's shape: a named result filled from a mapping of structs with a `string` member.
    function firstNotes(uint256 count) external view returns (Note[] memory result) {
        result = new Note[](count);
        for (uint256 i = 0; i < count; i++) {
            result[i] = notes[i];
        }
    }

    function firstNotesUnnamed(uint256 count) external view returns (Note[] memory) {
        Note[] memory result = new Note[](count);
        for (uint256 i = 0; i < count; i++) {
            result[i] = notes[i];
        }
        return result;
    }

    // Several dynamic members beside narrow scalars; skipped elements stay zeroed structs.
    function sparseEntries(uint256 count, uint256 stride) external view returns (Entry[] memory out) {
        out = new Entry[](count);
        for (uint256 i = 0; i < count; i++) {
            if (stride == 0 || i % stride == 0) {
                out[i] = entries[i];
            }
        }
    }

    // Early `return result` (zero-length array), reverse fill, fallthrough.
    function latest(uint256 count, bool early) external view returns (Note[] memory result) {
        if (early) return result;
        result = new Note[](count);
        uint256 id = count;
        for (uint256 i = 0; i < count; i++) {
            id -= 1;
            result[i] = notes[id];
        }
    }

    function empty() external pure returns (Note[] memory result) {}

    // `Panic(0x32)` on an out-of-bounds index (both legacy and via-IR copy the RHS struct before the bounds check, so a corrupt source triggers `Panic(0x22)` first).
    function outOfBounds(uint256 count, uint256 at) external view returns (Note[] memory result) {
        result = new Note[](count);
        result[at] = notes[at];
    }

    function fromPointer(uint256 count) external view returns (Note[] memory result) {
        result = new Note[](count);
        for (uint256 i = 0; i < count; i++) {
            Note storage n = notes[i];
            result[i] = n;
        }
    }

    function fromInbox(address who, uint256 count) external view returns (Note[] memory result) {
        result = new Note[](count);
        for (uint256 i = 0; i < count; i++) {
            result[i] = inbox[who][i];
        }
    }

    function pinnedTwice() external view returns (Note[] memory result) {
        result = new Note[](2);
        result[0] = pinned;
        result[1] = pinned;
    }

    // Arrays are references: a write through an alias is seen by the other binding.
    function aliasWrite(uint256 count, uint256 k) external view returns (Note[] memory) {
        Note[] memory a = new Note[](count);
        Note[] memory b = a;
        b[0] = notes[k];
        a = new Note[](count + 1);
        return b;
    }

    function lengthOf(uint256 count) external pure returns (uint256) {
        Note[] memory result = new Note[](count);
        return result.length;
    }

    // Flat structs: named and unnamed results, member writes, literals.
    function firstFlats(uint256 count) external view returns (Flat[] memory result) {
        result = new Flat[](count);
        for (uint256 i = 0; i < count; i++) {
            result[i] = flats[i];
            result[i].flag = !result[i].flag;
        }
    }

    function firstFlatsUnnamed(uint256 count) external view returns (Flat[] memory) {
        Flat[] memory out = new Flat[](count);
        for (uint256 i = 0; i < count; i++) {
            out[i] = flats[i];
        }
        return out;
    }

    function flatLiterals(uint256 a, uint256 b) external view returns (Flat[] memory result) {
        result = new Flat[](2);
        result[0] = Flat(msg.sender, a, true);
        result[1] = Flat(address(0), b, false);
    }

    // `while` early exit resetting the loop variable before `break` (#3030):
    // post-loop `v` must hold `resetVal` on break and `0` on normal exit.
    function whileResetBreakShift(uint256 start, uint256 stopAt, uint256 resetVal)
        external
        pure
        returns (uint256)
    {
        uint256 v = start;
        while (v != 0) {
            if (v == stopAt) {
                v = resetVal;
                break;
            }
            v >>= 1;
        }
        return v;
    }

    // Nested `if/else` where one arm updates the loop variable and `break`s.
    function whileResetBreakNested(uint256 start, uint256 stopAt, uint256 resetVal, bool alt)
        external
        pure
        returns (uint256, uint256)
    {
        uint256 v = start;
        uint256 acc = 0;
        while (v > 0) {
            if (v == stopAt) {
                if (alt) {
                    v = resetVal;
                    break;
                } else {
                    acc += 100;
                }
            }
            acc += v;
            v -= 1;
        }
        return (v, acc);
    }

    // Sentinel `while (v != sentinel)` resetting `v` before `break`.
    function whileResetBreakSentinel(uint256 start, uint256 sentinel, uint256 stopAt, uint256 resetVal)
        external
        pure
        returns (uint256)
    {
        uint256 v = start;
        while (v != sentinel) {
            if (v == stopAt) {
                v = resetVal;
                break;
            }
            v -= 1;
        }
        return v;
    }

    function setMessageLink(uint256 id, address account, uint256 previous, string calldata text) external {
        msgLinks[id] = MsgLink(previous, account);
        notes[id] = Note(account, text);
    }

    // `GreetingsRegistry.getLastMessages`-shaped loop: bounded by `numMessages++` + `if (numMessages == limit) break;`
    // with early exit resetting `currentMessageId = 0; break;`.
    function getLastMessages(uint256 startId, uint256 limit) external view returns (Note[] memory result) {
        uint256 currentMessageId = startId;
        if (currentMessageId != 0 && limit > 0) {
            result = new Note[](limit);
            uint256 numMessages = 0;
            while (currentMessageId != 0) {
                MsgLink memory message = msgLinks[currentMessageId];
                if (message.account == address(0)) {
                    currentMessageId = 0;
                    break;
                }
                result[numMessages] = notes[currentMessageId];
                numMessages++;
                if (numMessages == limit) {
                    break;
                }
                currentMessageId = message.previous;
            }
        }
    }

    // Observes post-loop `currentMessageId` and `numMessages` directly.
    function walkLinks(uint256 startId, uint256 limit) external view returns (uint256, uint256) {
        uint256 currentMessageId = startId;
        uint256 numMessages = 0;
        if (currentMessageId != 0 && limit > 0) {
            while (currentMessageId != 0) {
                MsgLink memory message = msgLinks[currentMessageId];
                if (message.account == address(0)) {
                    currentMessageId = 0;
                    break;
                }
                numMessages++;
                if (numMessages == limit) {
                    break;
                }
                currentMessageId = message.previous;
            }
        }
        return (currentMessageId, numMessages);
    }
}
