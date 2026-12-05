// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// The `#3102` reproduction: a `string` member of a mapping struct written per member
// and from a struct literal, and read back.
contract StructStringWrite {
    struct Entry {
        address account;
        string text;
    }
    mapping(uint256 => Entry) internal entries;

    function setLiteral(uint256 id, string calldata text) external {
        entries[id] = Entry({account: msg.sender, text: text});
    }

    function setMember(uint256 id, string calldata text) external {
        entries[id].account = msg.sender;
        entries[id].text = text;
    }

    function text(uint256 id) external view returns (string memory) {
        return entries[id].text;
    }

    function account(uint256 id) external view returns (address) {
        return entries[id].account;
    }
}

// The same constructs on a 2-key mapping struct, a top-level struct and `bytes` members.
contract StructStringMemberLayouts {
    struct Record {
        uint8 flags;
        bytes payload;
        address owner;
        string label;
        bool active;
    }
    mapping(uint256 => mapping(address => Record)) internal nested;
    Record internal top;

    function setNestedLiteral(uint256 k, string calldata label, bytes calldata payload) external {
        nested[k][msg.sender] = Record(7, payload, msg.sender, label, true);
    }

    function setNestedNamed(uint256 k, string memory label) external {
        nested[k][msg.sender] = Record({label: label, active: false, owner: address(0), payload: "", flags: 1});
    }

    function setTopMember(string calldata label) external {
        top.label = label;
        top.payload = bytes(label);
    }

    function copyTopToNested(uint256 k) external {
        nested[k][msg.sender].label = top.label;
    }

    function deleteTopLabel() external {
        delete top.label;
    }

    function nestedLabel(uint256 k) external view returns (string memory) {
        return nested[k][msg.sender].label;
    }

    function topLabelLength() external view returns (uint256) {
        string memory s = top.label;
        return bytes(s).length + top.payload.length;
    }
}
