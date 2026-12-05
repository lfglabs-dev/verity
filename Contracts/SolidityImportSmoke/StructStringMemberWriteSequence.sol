// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// `string`/`bytes` members of storage structs written per member and from struct literals,
// and read back (#3102), beside whole-struct copy and `delete` (#3028).
contract StructStringMemberWriteFixture {
    struct Entry {
        address account;
        uint8 tag;
        string text;
        bytes data;
        uint64 tail;
    }
    mapping(uint256 => Entry) internal entries;
    mapping(uint256 => mapping(address => Entry)) internal nested;
    Entry internal top;
    uint256 internal neighborSentinel;
    uint256 internal counter;

    function _bump() internal returns (address) {
        counter += 1;
        return address(uint160(counter));
    }

    function seedWord(uint256 slot, uint256 value) external {
        assembly { sstore(slot, value) }
    }

    function readWord(uint256 slot) external view returns (uint256 value) {
        assembly { value := sload(slot) }
    }

    function setMember(uint256 id, string calldata value) external {
        entries[id].account = msg.sender;
        entries[id].text = value;
    }

    function setMemberMemory(uint256 id, string memory value) external {
        entries[id].text = value;
    }

    function setData(uint256 id, bytes calldata value) external {
        entries[id].data = value;
    }

    function setEmpty(uint256 id) external {
        entries[id].text = "";
    }

    function setShortLiteral(uint256 id) external {
        entries[id].text = "lit";
    }

    function setLongLiteral(uint256 id) external {
        entries[id].data = "a string literal that spans more than one storage word";
    }

    function setFromStorage(uint256 to, uint256 from) external {
        entries[to].text = entries[from].text;
    }

    function setFromTop(uint256 to) external {
        entries[to].data = top.data;
    }

    function deleteText(uint256 id) external {
        delete entries[id].text;
    }

    function setLiteral(uint256 id, string calldata value, bytes calldata payload) external {
        entries[id] = Entry({text: value, account: msg.sender, tag: 3, data: payload, tail: 9});
    }

    function setPositional(uint256 id, string calldata value) external {
        entries[id] = Entry(msg.sender, 5, value, bytes(value), uint64(id));
    }

    function setPositionalMemory(uint256 id, string memory value) external {
        entries[id] = Entry(address(0), 6, value, "", 0);
    }

    function selfLiteral(uint256 id) external {
        entries[id] = Entry({
            account: entries[id].account,
            tag: entries[id].tag,
            text: entries[id].text,
            data: entries[id].data,
            tail: entries[id].tail
        });
    }

    function crossLiteral(uint256 to, uint256 from) external {
        entries[to] = Entry({data: entries[from].data, text: entries[to].text, tail: 1, tag: 2, account: msg.sender});
    }

    function panicOrder(uint256 x, uint256 y) external {
        entries[1] = Entry({tail: uint64(100 / y), text: "p", account: msg.sender, tag: uint8(x - 1), data: ""});
    }

    function statefulPositional(string calldata value) external {
        entries[7] = Entry(_bump(), uint8(counter), value, "", uint64(counter));
    }

    function copyEntry(uint256 from, uint256 to) external {
        entries[to] = entries[from];
    }

    function deleteEntry(uint256 id) external {
        delete entries[id];
    }

    function setNested(uint256 k, string calldata value) external {
        nested[k][msg.sender] = Entry(msg.sender, 4, value, "", 4);
        nested[k][msg.sender].data = bytes(value);
    }

    function setTop(string calldata value, bytes calldata payload) external {
        top = Entry({account: msg.sender, tag: 8, text: value, data: payload, tail: 8});
    }

    function setTopMember(string calldata value) external {
        top.text = value;
    }

    function text(uint256 id) external view returns (string memory) {
        return entries[id].text;
    }

    function data(uint256 id) external view returns (bytes memory) {
        return entries[id].data;
    }

    function textLength(uint256 id) external view returns (uint256) {
        return bytes(entries[id].text).length;
    }

    function memoryText(uint256 id) external view returns (string memory) {
        string memory s = entries[id].text;
        return s;
    }

    function nestedText(uint256 k) external view returns (string memory) {
        return nested[k][msg.sender].text;
    }

    function topText() external view returns (string memory) {
        return top.text;
    }

    function inspect(uint256 id) external view returns (address, uint8, uint64) {
        return (entries[id].account, entries[id].tag, entries[id].tail);
    }
}
