// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// An assembly cursor into a freshly allocated local buffer, written as any sum of the buffer and
// offsets (#3265). A helper that only writes its own fresh buffer does not write memory that a
// sibling argument of `abi.encodePacked` reads, so its order beside that sibling is not
// observable. `check_yul_buffer_cursor_sum.py` runs every root A/B/C on both pipelines.
contract YulBufferCursorSum {
    string private constant NAME = "Sums";
    bytes16 private constant DIGITS = "0123456789abcdef";

    function _log10(uint256 v) internal pure returns (uint256 r) {
        unchecked {
            if (v >= 10 ** 64) { v /= 10 ** 64; r += 64; }
            if (v >= 10 ** 32) { v /= 10 ** 32; r += 32; }
            if (v >= 10 ** 16) { v /= 10 ** 16; r += 16; }
            if (v >= 10 ** 8) { v /= 10 ** 8; r += 8; }
            if (v >= 10 ** 4) { v /= 10 ** 4; r += 4; }
            if (v >= 10 ** 2) { v /= 10 ** 2; r += 2; }
            if (v >= 10) { r += 1; }
        }
    }

    // `add(add(buffer, 0x20), length)`: the buffer in the inner sum.
    function _left(uint256 v) internal pure returns (string memory) {
        unchecked {
            uint256 length = _log10(v) + 1;
            string memory buffer = new string(length);
            uint256 ptr;
            assembly ("memory-safe") {
                ptr := add(add(buffer, 0x20), length)
            }
            while (true) {
                ptr--;
                assembly ("memory-safe") {
                    mstore8(ptr, byte(mod(v, 10), DIGITS))
                }
                v /= 10;
                if (v == 0) break;
            }
            return buffer;
        }
    }

    // `add(length, add(0x20, buffer))`: the buffer last.
    function _right(uint256 v) internal pure returns (string memory) {
        unchecked {
            uint256 length = _log10(v) + 1;
            string memory buffer = new string(length);
            uint256 ptr;
            assembly ("memory-safe") {
                ptr := add(length, add(0x20, buffer))
            }
            while (true) {
                ptr--;
                assembly ("memory-safe") {
                    mstore8(ptr, byte(mod(v, 10), DIGITS))
                }
                v /= 10;
                if (v == 0) break;
            }
            return buffer;
        }
    }

    function constantFirst(uint256 x) external pure returns (string memory) {
        return string(abi.encodePacked(NAME, " v", _left(x)));
    }

    function constantLast(uint256 x) external pure returns (string memory) {
        return string(abi.encodePacked(_left(x), " v", NAME));
    }

    function memoryFirst(uint256 x) external pure returns (string memory) {
        bytes memory label = abi.encodePacked(x, "#");
        return string(abi.encodePacked(label, _left(x)));
    }

    function memoryLast(uint256 x) external pure returns (string memory) {
        bytes memory label = abi.encodePacked(x, "#");
        return string(abi.encodePacked(_left(x), label));
    }

    function rightSum(uint256 x) external pure returns (string memory) {
        bytes memory label = abi.encodePacked(x, "#");
        return string(abi.encodePacked(label, _right(x), NAME));
    }

    function several(uint256 x) external pure returns (string memory) {
        return string(abi.encodePacked(NAME, " v", _left(x), ".", _right(x / 7), ".", _left(x % 1000)));
    }
}
