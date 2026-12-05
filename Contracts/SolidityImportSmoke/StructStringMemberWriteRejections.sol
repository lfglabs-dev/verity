// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// Adjacent shapes that stay outside the `#3102` slice and must fail closed at the construct.
contract StructStringMemberRejections {
    struct Inner {
        uint64 n;
        string label;
    }
    struct Outer {
        address owner;
        Inner inner;
    }
    struct Entry {
        address account;
        string text;
    }
    struct WithArray {
        string text;
        uint256[] values;
    }
    mapping(uint256 => Outer) internal outers;
    mapping(uint256 => Entry) internal entries;
    mapping(uint256 => WithArray) internal withArrays;
    uint256 internal counter;

    function _bump() internal returns (address) {
        counter += 1;
        return address(uint160(counter));
    }

    function writeNestedLabel(uint256 k, string calldata label) external {
        outers[k].inner.label = label;
    }

    function assignWithArray(uint256 k, string calldata text) external {
        withArrays[k] = WithArray(text, new uint256[](0));
    }

    function namedStatefulArgument(uint256 k, string calldata text) external {
        entries[k] = Entry({text: text, account: _bump()});
    }

    function memoryReferenceBesideCall(uint256 k, string memory text) external {
        entries[k] = Entry(_bump(), text);
    }

    function assignFromMemoryStruct(uint256 k, string calldata text) external {
        Entry memory e = Entry(msg.sender, text);
        entries[k] = e;
    }
}
