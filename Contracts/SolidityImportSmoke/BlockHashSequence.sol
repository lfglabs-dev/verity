// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IHashView {
    function rate(bytes32 hash, uint256 number) external view returns (uint256);
}

// `blockhash(n)`: the hash of one of the 256 blocks before the current one, otherwise `0`.
contract BlockHashSequence {
    uint256 private total;
    bytes32 private last;
    mapping(uint256 => bytes32) private seen;

    event Recorded(uint256 indexed number, bytes32 indexed hash, bytes32 next);
    event Listed(uint256 indexed number, bytes32 indexed hash, bytes32[] hashes, bytes32 next);

    error Refused(uint256 code);
    error Found(bytes32 hash);

    // The bare read, at any argument.
    function hashOf(uint256 n) external view returns (bytes32) {
        return blockhash(n);
    }

    function previous() external view returns (bytes32) {
        return blockhash(block.number - 1);
    }

    function back(uint256 distance) external view returns (bytes32) {
        return blockhash(block.number - distance);
    }

    function wrappingBack(uint256 distance) external view returns (bytes32) {
        unchecked {
            return blockhash(block.number - distance);
        }
    }

    function narrow(uint64 n) external view returns (bytes32) {
        return blockhash(n);
    }

    function nested(uint256 n) external view returns (bytes32) {
        return blockhash(uint256(blockhash(n)));
    }

    // Values: a local, a condition, a short circuit, a conditional arm, a comparison.
    function bound(uint256 n) external view returns (uint256) {
        bytes32 found = blockhash(n);
        if (found == bytes32(0)) return n;
        return uint256(found) % 1000;
    }

    function known(uint256 n) external view returns (bool) {
        if (blockhash(n) != bytes32(0)) return true;
        return false;
    }

    function guarded(bool flag, uint256 distance) external view returns (bool) {
        return flag && blockhash(block.number - distance) != bytes32(0);
    }

    function chosen(bool flag, uint256 distance) external view returns (bytes32) {
        return flag ? blockhash(block.number - distance) : bytes32(distance);
    }

    function refuse(uint256 n) external view {
        if (blockhash(n) != bytes32(0)) revert Found(blockhash(n));
    }

    // Writes, an event and arguments.
    function store(uint256 n) external {
        total += 1;
        last = blockhash(n);
        seen[n] = last;
    }

    function around(uint256 n) external returns (bool) {
        bytes32 before = blockhash(n);
        total += 1;
        last = before;
        return before == blockhash(n);
    }

    function emitted(uint256 n) external {
        emit Recorded(n, blockhash(n), blockhash(n + 1));
    }

    function listed(uint256 n, bytes32[] calldata hashes) external {
        emit Listed(n, blockhash(n), hashes, blockhash(n + 1));
    }

    function helper(uint256 n) external view returns (bytes32) {
        return _mix(blockhash(n), n);
    }

    function callArgument(IHashView target, uint256 n) external view returns (uint256) {
        return target.rate(blockhash(n), n);
    }

    function callArgumentBack(IHashView target, uint256 distance, uint256 d)
        external
        view
        returns (uint256)
    {
        return target.rate(blockhash(block.number - distance), 7 / d);
    }

    // Encoded beside other arguments.
    function seed(bytes1 op, bytes32[] calldata handles, uint256 distance) external view returns (bytes32) {
        return keccak256(
            abi.encodePacked("seed", op, handles, blockhash(block.number - distance), block.timestamp)
        );
    }

    function packed(uint256 n, uint8 tag) external view returns (bytes memory) {
        return abi.encodePacked(tag, blockhash(n), n);
    }

    function encoded(uint256 n, uint8 tag) external view returns (bytes memory) {
        return abi.encode(tag, blockhash(n), n);
    }

    function hashThenDivision(uint256 distance, uint256 d) external view returns (bytes memory) {
        return abi.encodePacked(blockhash(block.number - distance), 7 / d);
    }

    function divisionThenHash(uint256 distance, uint256 d) external view returns (bytes memory) {
        return abi.encodePacked(7 / d, blockhash(block.number - distance));
    }

    // The argument reads `total` before the sibling writes it, or after.
    function encodedHashThenBump(uint256 step) external returns (bytes memory) {
        return abi.encode(blockhash(block.number - total), _bump(step), total);
    }

    function encodedBumpThenHash(uint256 step) external returns (bytes memory) {
        return abi.encode(_bump(step), blockhash(block.number - total), total);
    }

    function hashThenGuard(uint256 distance, uint256 code) external returns (bytes memory) {
        return abi.encode(blockhash(block.number - distance), _guard(code));
    }

    function guardThenHash(uint256 distance, uint256 code) external returns (bytes memory) {
        return abi.encode(_guard(code), blockhash(block.number - distance));
    }

    // The same with a helper that writes the memory word the argument reads.
    function memoryThenShift(uint256 distance, uint256 step) external view returns (bytes memory) {
        uint256[] memory words = new uint256[](1);
        words[0] = distance;
        return abi.encode(blockhash(block.number - words[0]), _shift(words, step), words[0]);
    }

    function shiftThenMemory(uint256 distance, uint256 step) external view returns (bytes memory) {
        uint256[] memory words = new uint256[](1);
        words[0] = distance;
        return abi.encode(_shift(words, step), blockhash(block.number - words[0]), words[0]);
    }

    function folded(uint256 count) external view returns (bytes32 result) {
        for (uint256 i = 0; i < count; i++) {
            result = keccak256(abi.encodePacked(result, blockhash(block.number - i)));
        }
    }

    function setTotal(uint256 value) external {
        total = value;
    }

    function _mix(bytes32 hash, uint256 n) internal pure returns (bytes32) {
        return hash ^ bytes32(n);
    }

    function _bump(uint256 step) internal returns (uint256) {
        total += step;
        return total;
    }

    function _guard(uint256 code) internal returns (uint256) {
        if (code == 0) revert Refused(code);
        total = code;
        return code;
    }

    function _shift(uint256[] memory words, uint256 step) internal pure returns (uint256) {
        words[0] += step;
        return step;
    }
}
