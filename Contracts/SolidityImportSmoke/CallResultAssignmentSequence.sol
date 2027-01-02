// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// A typed interface call's result assigned straight to an element or a member (#3265): a memory
// array element (constant and storage-read index), a storage array element, a mapping value with
// a computed key, a storage struct member reached through a slot helper (whole word and packed),
// plain and packed storage struct members, a mapping and a fixed array inside a struct, compound
// assignments, a `view` callee and a state-changing callee's narrow return word. solc evaluates
// the whole right-hand side first on 0.8.24, 0.8.27, 0.8.28 and 0.8.34, legacy and via-IR, then the target's base, index or key, the
// bounds check and the packed slot read, then writes. The callee's re-entrant `poke(77)` pops
// `values`, moves `index` to 1 (so a bounds check made after the call can fail), writes packed
// neighbours and the target words; an even `poke` moves `index` back to 0.
// `check_call_result_assignment.py` runs it A/B/C against `ReentrantCallbackHook`.

interface ICallResultTarget {
    function next() external returns (uint256);
    function peek() external view returns (uint256);
    function narrow() external returns (uint8);
}

contract CallResultAssignmentSequence {
    error Refused(uint256 code);

    struct Data {
        uint256 zero;
        uint256 one;
    }

    struct Packed {
        uint128 lo;
        uint128 hi;
    }

    struct Nested {
        mapping(uint256 => uint256) map;
        uint256[1] single;
    }

    uint256[] public values;
    uint256 public index;
    Packed public packed;
    mapping(uint256 => uint256) public entries;
    uint256 public trace;
    uint256 public seen;
    Data public plain;
    mapping(uint256 => Packed) public records;
    mapping(uint256 => Nested) private nested;

    function _data() private pure returns (Data storage $) {
        assembly {
            $.slot := 0x1000
        }
    }

    function _packed() private pure returns (Packed storage $) {
        assembly {
            $.slot := 0x2000
        }
    }

    function _key() internal returns (uint256) {
        trace = trace * 10 + 4;
        return index + 1;
    }

    function _seed() internal {
        if (values.length < 2) {
            values.push(1);
            values.push(2);
        }
    }

    function poke(uint256 value) external {
        if (value % 2 == 1 && values.length > 0) {
            values.pop();
        }
        index = value % 2;
        packed.hi = uint128(value);
        _packed().hi = uint128(value);
        _data().zero = value + 1;
        _data().one = value;
        entries[1] = value + 3;
        entries[2] = value;
        records[0].hi = uint128(value + 4);
        records[1].lo = uint128(value + 5);
        records[1].hi = uint128(value + 6);
        nested[0].map[1] = value + 7;
        nested[0].map[2] = value + 8;
        nested[0].single[0] = value + 9;
        trace = trace * 10 + 9;
    }

    function refuse() external pure {
        revert Refused(9);
    }

    function reset(address) external {
        index = 0;
    }

    function namespacedMember(address target) external {
        _data().zero = ICallResultTarget(target).next();
    }

    function memoryConstant(address target) external {
        uint256[] memory a = new uint256[](1);
        a[0] = ICallResultTarget(target).next();
        seen = a[0] + index;
    }

    function memoryIndexed(address target) external {
        uint256[] memory a = new uint256[](1);
        a[index] = ICallResultTarget(target).next();
        seen = a[0] + 1;
    }

    function storageElement(address target) external {
        _seed();
        values[index] = ICallResultTarget(target).next();
    }

    function mappingKey(address target) external {
        entries[_key()] = ICallResultTarget(target).next();
    }

    function packedNamespaced(address target) external {
        _packed().lo = uint128(ICallResultTarget(target).next());
    }

    function packedPlain(address target) external {
        packed.lo = uint128(ICallResultTarget(target).next());
    }

    function plainMember(address target) external {
        plain.one = ICallResultTarget(target).next();
    }

    function compoundElement(address target) external {
        _seed();
        values[index] += ICallResultTarget(target).next();
    }

    function compoundMapping(address target) external {
        entries[_key()] += ICallResultTarget(target).next();
    }

    function compoundNamespaced(address target) external {
        _data().one += ICallResultTarget(target).next();
    }

    function viewElement(address target) external {
        _seed();
        values[index] = ICallResultTarget(target).peek();
    }

    function narrowElement(address target) external {
        _seed();
        values[0] = ICallResultTarget(target).narrow();
    }

    // A target that cannot revert, but whose key `index` the callee moves from 0 to 1.
    function stateKey(address target) external {
        index = 0;
        entries[index] = ICallResultTarget(target).next();
    }

    function packedCompound(address target) external {
        packed.lo += uint128(ICallResultTarget(target).next());
    }

    // A pointer bound before the call keeps the slot it had then.
    function pointerMember(address target) external {
        index = 0;
        Packed storage record = records[index];
        record.lo = uint128(ICallResultTarget(target).next());
    }

    // The old value is read after the call, at the key the callee moved.
    function nestedMappingCompound(address target) external {
        nested[0].map[_key()] += ICallResultTarget(target).next();
    }

    // `index` moves out of bounds of the one-element array during the call.
    function nestedFixedElement(address target) external {
        nested[0].single[index] = ICallResultTarget(target).next();
    }
}
