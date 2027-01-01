// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IStructArrayMemberCallee {
    function ping(uint256 id) external;
}

/// Reads and writes of a namespaced storage struct that holds an `Item[]` member whose `Item` has a
/// `string`, after a typed external call: a scalar behind the array, its `.length` and an element.
contract NamespacedStructArrayMemberPostCall {
    struct Item {
        uint256 id;
        string name;
    }

    struct Layout {
        Item[] items;
        uint256 total;
    }

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := 0x1000
        }
    }

    function store(uint256 v) external {
        _layout().total = v;
    }

    function pingThenTotal(address target) external returns (uint256) {
        IStructArrayMemberCallee(target).ping(0);
        return _layout().total;
    }

    function pingThenLength(address target) external returns (uint256) {
        IStructArrayMemberCallee(target).ping(0);
        return _layout().items.length;
    }

    function pingThenElement(address target, uint256 i) external returns (uint256) {
        IStructArrayMemberCallee(target).ping(i);
        return _layout().items[i].id;
    }

    function pingThenSetTotal(address target) external {
        IStructArrayMemberCallee(target).ping(0);
        _layout().total = 9;
    }

    function pingThenSetElement(address target, uint256 i) external {
        IStructArrayMemberCallee(target).ping(i);
        _layout().items[i].id = 9;
    }
}
