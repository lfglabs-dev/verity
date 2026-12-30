// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IMappingArrayCallee {
    function ping(uint256 id) external;
}

/// Reads of array-valued, three-key and `bytes`-valued mapping members of a namespaced storage
/// struct after a typed external call, and writes of the last two. The callee may re-enter, so each read observes what the call left in storage.
contract NamespacedArrayPostCall {
    /// @custom:storage-location erc7201:fixture.storage.MappingArrays
    struct Layout {
        uint256 total;
        mapping(uint256 => address[]) members;
        mapping(uint256 => mapping(bytes32 => uint64[])) stamps;
        mapping(uint256 => mapping(uint256 => mapping(uint256 => uint128))) cube;
        mapping(uint256 => bytes) blobs;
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

    function store(uint256 id, uint256 v) external {
        Layout storage $ = _layout();
        $.cube[id][id + 1][id + 2] = uint128(v);
        $.blobs[id] = abi.encodePacked(v);
    }

    function pingThenCube(address target, uint256 id) external returns (uint256) {
        IMappingArrayCallee(target).ping(id);
        return _layout().cube[id][id + 1][id + 2];
    }

    function pingThenBlobLength(address target, uint256 id) external returns (uint256) {
        IMappingArrayCallee(target).ping(id);
        return _layout().blobs[id].length;
    }

    function pingThenBlob(address target, uint256 id) external returns (uint256) {
        IMappingArrayCallee(target).ping(id);
        return uint256(bytes32(_layout().blobs[id]));
    }

    function pingThenSetCube(address target, uint256 id) external {
        IMappingArrayCallee(target).ping(id);
        _layout().cube[id][id + 1][id + 2] = 9;
    }

    function pingThenSetBlob(address target, uint256 id) external {
        IMappingArrayCallee(target).ping(id);
        _layout().blobs[id] = "ab";
    }

    function pingThenDeleteBlob(address target, uint256 id) external {
        IMappingArrayCallee(target).ping(id);
        delete _layout().blobs[id];
    }
}
