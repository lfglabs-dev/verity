// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

interface ITransferTarget {
    function transfer(address to, uint256 amount) external returns (bool);
    function approve(address spender, uint256 amount) external returns (bool);
}

/// Inline-assembly calls whose output range is the scratch word `0x00`, which the block did not
/// write. A return of fewer than 32 bytes leaves the end of that word as solc's code generator
/// left it: here `key`, the last mapping key hashed before the call.
contract ScratchOutputCallFixture {
    mapping(uint256 => uint256) private marks;
    uint256 private completed;

    error CallRejected(address target);
    error MarkRefused(uint256 key, uint256 amount);

    function strictCall(address target, uint256 key, uint256 amount) external {
        marks[key] = amount;
        _requireAccepted(target, abi.encodeCall(ITransferTarget.transfer, (msg.sender, amount)));
        completed += marks[key] + 1;
    }

    function lenientCall(address target, uint256 key, uint256 amount) external returns (bool accepted) {
        marks[key] = amount;
        accepted = _accepted(target, abi.encodeCall(ITransferTarget.transfer, (msg.sender, amount)));
        if (accepted) completed += 1;
    }

    /// Retries through a zero amount: up to three calls, each with its own leftover word.
    function resetThenCall(address target, uint256 key, uint256 amount) external {
        marks[key] = amount;
        bytes memory approval = abi.encodeCall(ITransferTarget.approve, (msg.sender, amount));
        if (!_accepted(target, approval)) {
            _requireAccepted(target, abi.encodeCall(ITransferTarget.approve, (msg.sender, 0)));
            _requireAccepted(target, approval);
        }
        completed += 1;
    }

    /// The three observations of the block, unprocessed.
    function rawCall(address target, uint256 key, uint256 amount)
        external
        returns (bool success, uint256 size, uint256 word)
    {
        marks[key] = amount;
        bytes memory data = abi.encodeCall(ITransferTarget.transfer, (msg.sender, amount));
        assembly ("memory-safe") {
            success := call(gas(), target, 0, add(data, 0x20), mload(data), 0, 0x20)
            size := returndatasize()
            word := mload(0)
        }
    }

    /// Each iteration calls with the same data and hashes another key first.
    function repeatedCall(address target, uint256 key, uint256 count) external returns (uint256 accepted) {
        bytes memory data = abi.encodeCall(ITransferTarget.transfer, (msg.sender, 1));
        for (uint256 i = 0; i < count; i++) {
            marks[key ^ i] = i;
            if (_accepted(target, data)) accepted += 1;
        }
    }

    /// Re-entry points for the callee.
    function mark(uint256 key, uint256 amount) external {
        marks[key] += amount;
    }

    function refuse(uint256 key, uint256 amount) external {
        marks[key] = amount;
        revert MarkRefused(key, amount);
    }

    function read(uint256 key) external view returns (uint256, uint256) {
        return (completed, marks[key]);
    }

    function _requireAccepted(address target, bytes memory data) private {
        uint256 size;
        uint256 word;
        assembly ("memory-safe") {
            let success := call(gas(), target, 0, add(data, 0x20), mload(data), 0, 0x20)
            if iszero(success) {
                let ptr := mload(0x40)
                returndatacopy(ptr, 0, returndatasize())
                revert(ptr, returndatasize())
            }
            size := returndatasize()
            word := mload(0)
        }
        if (size == 0 ? target.code.length == 0 : word != 1) {
            revert CallRejected(target);
        }
    }

    function _accepted(address target, bytes memory data) private returns (bool) {
        bool success;
        uint256 size;
        uint256 word;
        assembly ("memory-safe") {
            success := call(gas(), target, 0, add(data, 0x20), mload(data), 0, 0x20)
            size := returndatasize()
            word := mload(0)
        }
        return success && (size == 0 ? target.code.length > 0 : word == 1);
    }
}
