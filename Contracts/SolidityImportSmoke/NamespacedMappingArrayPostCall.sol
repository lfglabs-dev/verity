// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IMappingArrayCallee {
    function ping(uint256 id) external;
}

/// Reads of array-valued mapping members of a namespaced storage struct after a typed external
/// call. The callee may re-enter, so each read observes what the call left in storage.
contract NamespacedArrayPostCall {
    /// @custom:storage-location erc7201:fixture.storage.MappingArrays
    struct Layout {
        uint256 total;
        mapping(uint256 => address[]) members;
        mapping(uint256 => mapping(bytes32 => uint64[])) stamps;
    }

    bytes32 private constant LOCATION = 0xdf883a964ce7c74028a3bf57b2ab87d874c98f706727f356af25898adc90ed00;

    function _layout() private pure returns (Layout storage $) {
        assembly {
            $.slot := LOCATION
        }
    }

    function add(uint256 id, address who) external {
        Layout storage $ = _layout();
        $.members[id].push(who);
        $.stamps[id][bytes32(id)].push(uint64(uint160(who)));
    }

    function pingThenLength(address target, uint256 id) external returns (uint256) {
        IMappingArrayCallee(target).ping(id);
        return _layout().members[id].length;
    }

    function pingThenLast(address target, uint256 id) external returns (uint256) {
        IMappingArrayCallee(target).ping(id);
        uint64[] storage s = _layout().stamps[id][bytes32(id)];
        if (s.length == 0) return 0;
        return s.length * 1000 + s[s.length - 1];
    }
}
