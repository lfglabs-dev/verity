// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Root `bytes[] calldata` arrays (beside `address[]` and `uint256[]` calldata arrays) used as
// values, in the shape of a batch dispatcher: passed on (named arguments, in declaration order) to
// internal and `super` helpers, ABI-encoded with `abi.encode` (alone, and between other static
// and dynamic arguments) and hashed, read element by element in loops whose condition is a
// conjunction of two length tests, emitted per element (the data arguments of an event fail in
// source order), and forwarded element by element with `target.call{value: v}(data)`. The targets
// are real contracts that record every call and answer with one configured reply, or revert with
// it.

abstract contract BatchDigestBase {
    function digestBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt
    ) public pure virtual returns (bytes32) {
        return keccak256(abi.encode(targets, values, payloads, predecessor, salt));
    }
}

contract BatchCalldataArrayFixture is BatchDigestBase {
    error LengthMismatch(uint256 targets, uint256 payloads, uint256 values);
    error DelayTooShort(uint256 required, uint256 delay);
    error AlreadyQueued(bytes32 id);
    error NotReady(bytes32 id);
    error FailedCall();

    event Queued(bytes32 indexed id, uint256 indexed index, address target, uint256 value, bytes data,
        bytes32 predecessor, uint256 delay);
    event Ran(bytes32 indexed id, uint256 indexed index, address target, uint256 value, bytes data);
    event Announced(uint256 indexed index, address target, bytes data, uint256 count);
    event AnnouncedReversed(uint256 indexed index, bytes data, address target, uint256 count);

    mapping(bytes32 => uint256) private readyAt;
    uint256 private baseDelay;

    function setBaseDelay(uint256 delay) external {
        baseDelay = delay;
    }

    function digestBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt
    ) public pure override returns (bytes32) {
        return super.digestBatch({targets: targets, values: values, payloads: payloads, predecessor: predecessor, salt: salt});
    }

    // The array alone, and between other dynamic and static arguments.
    function digestPayloads(bytes[] calldata payloads) external pure returns (bytes32) {
        return keccak256(abi.encode(payloads));
    }

    function digestMixed(uint256 tag, bytes calldata extra, bytes[] calldata payloads,
        uint256[] calldata amounts) external pure returns (bytes32) {
        return keccak256(abi.encode(tag, extra, payloads, amounts));
    }

    function digestPair(bytes[] calldata first, bytes32 mark, bytes[] calldata second)
        external pure returns (bytes32) {
        return keccak256(abi.encode(first, mark, second));
    }

    function delayOf(address target, bytes calldata data) public view returns (uint256) {
        if (target == address(this) || data.length < 4) return baseDelay;
        return baseDelay + data.length / 16;
    }

    // The two length tests commute: the loop runs to the shorter of the two arrays.
    function weigh(uint256[] calldata a, uint256[] calldata b) external pure returns (uint256 sum) {
        for (uint256 i = 0; i < b.length && i < a.length; ++i) {
            sum += a[i] * 3 + b[i];
        }
    }

    function queueBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt,
        uint256 delay
    ) public {
        uint256 required = 0;
        // A length mismatch is reported by `_queueBatch`.
        for (uint256 i = 0; i < targets.length && i < payloads.length; ++i) {
            uint256 operationDelay = delayOf({target: targets[i], data: payloads[i]});
            required = operationDelay > required ? operationDelay : required;
        }
        if (delay < required) revert DelayTooShort(required, delay);
        _queueBatch({targets: targets, values: values, payloads: payloads, predecessor: predecessor, salt: salt, delay: delay});
    }

    function _queueBatch(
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
        bytes32 id = digestBatch(targets, values, payloads, predecessor, salt);
        if (readyAt[id] != 0) revert AlreadyQueued(id);
        readyAt[id] = block.timestamp + delay;
        for (uint256 i = 0; i < targets.length; ++i) {
            emit Queued(id, i, targets[i], values[i], payloads[i], predecessor, delay);
        }
    }

    function runBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt
    ) public {
        if (targets.length != values.length || targets.length != payloads.length) {
            revert LengthMismatch(targets.length, payloads.length, values.length);
        }
        bytes32 id = digestBatch(targets, values, payloads, predecessor, salt);
        uint256 when = readyAt[id];
        if (when <= 1 || when > block.timestamp) revert NotReady(id);
        for (uint256 i = 0; i < targets.length; ++i) {
            address target = targets[i];
            uint256 value = values[i];
            bytes calldata payload = payloads[i];
            _dispatch(target, value, payload);
            emit Ran(id, i, target, value, payload);
        }
        readyAt[id] = 1;
    }

    function _dispatch(address target, uint256 value, bytes calldata data) internal {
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

    // Two data arguments that can each fail: an index past `targets` (Panic 0x32) and a
    // `bytes[]` element that is out of range or malformed. They fail in source order.
    function announce(address[] calldata targets, bytes[] calldata payloads, uint256 count) external {
        for (uint256 i = 0; i < count; ++i) {
            emit Announced(i, targets[i], payloads[i], count);
        }
    }

    function announceReversed(address[] calldata targets, bytes[] calldata payloads, uint256 count) external {
        for (uint256 i = 0; i < count; ++i) {
            emit AnnouncedReversed(i, payloads[i], targets[i], count);
        }
    }

    function stateOf(bytes32 id) external view returns (uint256) {
        return readyAt[id];
    }
}

// Shapes that keep a located rejection.
contract BatchCalldataArrayUnsupported {
    event Bumped(uint256 indexed index, uint256 count, bytes data);

    string private label;
    uint256 private counter;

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

    // A disjunction of length tests: the loop runs to the longer array, and reads past the shorter.
    function disjunction(uint256[] calldata a, uint256[] calldata b) external pure returns (uint256 n) {
        for (uint256 i = 0; i < a.length || i < b.length; ++i) {
            n += i;
        }
    }

    // A conjunction with a third operand.
    function threeTests(uint256[] calldata a, uint256[] calldata b, uint256 limit)
        external pure returns (uint256 n) {
        for (uint256 i = 0; i < a.length && i < b.length && i < limit; ++i) {
            n += a[i] + b[i];
        }
    }

    // A helper that reassigns its `bytes[] calldata` parameter.
    function _swap(bytes[] calldata first, bytes[] calldata second) internal pure returns (uint256) {
        first = second;
        return first.length;
    }

    function reassigned(bytes[] calldata first, bytes[] calldata second) external pure returns (uint256) {
        return _swap(first, second);
    }

    // The array copied to memory, and returned.
    function toMemory(bytes[] calldata payloads) external pure returns (uint256) {
        bytes[] memory copy = payloads;
        return copy.length;
    }

    function passThrough(bytes[] calldata payloads) external pure returns (bytes[] calldata) {
        return payloads;
    }

    function _bump() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    // An event data argument that writes state beside a `bytes[]` element: the order of the write
    // against the element's tail check is not modelled.
    function bumped(bytes[] calldata payloads, uint256 i) external {
        emit Bumped(i, _bump(), payloads[i]);
    }
}
