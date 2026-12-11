// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Root `bytes[] calldata` (beside `address[]` and `uint256[]` calldata arrays) used as a value,
// in the shape of a batch scheduler: passed on (named arguments, in declaration order) to
// internal and `super` helpers, ABI-encoded with `abi.encode` and hashed, read element by
// element in a loop whose condition is a conjunction of two length tests, emitted per
// element, and executed element by element with `target.call{value: v}(data)`. The targets
// are a real contract that records and echoes its calldata, and refuses some of it.

contract BatchCallTarget {
    event Received(address sender, uint256 value, bytes data);

    uint256 private calls;
    bytes32 private lastHash;

    fallback() external payable {
        if (msg.data.length > 0 && uint8(msg.data[0]) == 0xff) revert("refused");
        calls += 1;
        lastHash = keccak256(msg.data);
        emit Received(msg.sender, msg.value, msg.data);
    }
}

abstract contract BatchHashBase {
    function hashBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt
    ) public pure virtual returns (bytes32) {
        return keccak256(abi.encode(targets, values, payloads, predecessor, salt));
    }
}

contract BatchCalldataArrayFixture is BatchHashBase {
    error LengthMismatch(uint256 targets, uint256 payloads, uint256 values);
    error DelayTooShort(uint256 required, uint256 delay);
    error AlreadyScheduled(bytes32 id);
    error NotReady(bytes32 id);
    error FailedCall();

    event Scheduled(bytes32 indexed id, uint256 indexed index, address target, uint256 value, bytes data,
        bytes32 predecessor, uint256 delay);
    event Executed(bytes32 indexed id, uint256 indexed index, address target, uint256 value, bytes data);

    mapping(bytes32 => uint256) private timestamps;
    uint256 private baseDelay;

    function setBaseDelay(uint256 delay) external {
        baseDelay = delay;
    }

    function hashBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt
    ) public pure override returns (bytes32) {
        return super.hashBatch({targets: targets, values: values, payloads: payloads, predecessor: predecessor, salt: salt});
    }

    function delayOf(address target, bytes calldata data) public view returns (uint256) {
        if (target == address(this) || data.length < 4) return baseDelay;
        return baseDelay + data.length;
    }

    function scheduleBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt,
        uint256 delay
    ) public {
        uint256 required = 0;
        // A length mismatch is reported by `_scheduleBatch`.
        for (uint256 i = 0; i < targets.length && i < payloads.length; ++i) {
            uint256 operationDelay = delayOf({target: targets[i], data: payloads[i]});
            required = operationDelay > required ? operationDelay : required;
        }
        if (delay < required) revert DelayTooShort(required, delay);
        _scheduleBatch({targets: targets, values: values, payloads: payloads, predecessor: predecessor, salt: salt, delay: delay});
    }

    function _scheduleBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt,
        uint256 delay
    ) internal {
        if (targets.length != values.length || targets.length != payloads.length) {
            revert LengthMismatch(targets.length, payloads.length, values.length);
        }
        bytes32 id = hashBatch(targets, values, payloads, predecessor, salt);
        if (timestamps[id] != 0) revert AlreadyScheduled(id);
        timestamps[id] = block.timestamp + delay;
        for (uint256 i = 0; i < targets.length; ++i) {
            emit Scheduled(id, i, targets[i], values[i], payloads[i], predecessor, delay);
        }
    }

    function executeBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt
    ) public payable {
        if (targets.length != values.length || targets.length != payloads.length) {
            revert LengthMismatch(targets.length, payloads.length, values.length);
        }
        bytes32 id = hashBatch(targets, values, payloads, predecessor, salt);
        uint256 readyAt = timestamps[id];
        if (readyAt <= 1 || readyAt > block.timestamp) revert NotReady(id);
        for (uint256 i = 0; i < targets.length; ++i) {
            address target = targets[i];
            uint256 value = values[i];
            bytes calldata payload = payloads[i];
            _execute(target, value, payload);
            emit Executed(id, i, target, value, payload);
        }
        timestamps[id] = 1;
    }

    function _execute(address target, uint256 value, bytes calldata data) internal {
        (bool success, bytes memory returndata) = target.call{value: value}(data);
        if (!success) {
            if (returndata.length > 0) {
                assembly {
                    revert(add(returndata, 0x20), mload(returndata))
                }
            }
            revert FailedCall();
        }
    }

    function stateOf(bytes32 id) external view returns (uint256) {
        return timestamps[id];
    }
}

// Shapes that keep a located rejection.
contract BatchCalldataArrayUnsupported {
    string private label;

    // A storage `string` beside a `bytes[] calldata` argument: solc reads it while encoding.
    function storageSibling(bytes[] calldata payloads) external view returns (bytes32) {
        return keccak256(abi.encode(payloads, label));
    }

    // A conjunction of length tests over memory arrays.
    function memoryBound(uint256[] memory a, uint256[] memory b) external pure returns (uint256 n) {
        for (uint256 i = 0; i < a.length && i < b.length; ++i) {
            n += a[i] + b[i];
        }
    }
}
