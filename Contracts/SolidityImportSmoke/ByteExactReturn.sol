// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A terminal `return(offset, size)` over a raw memory slice: the frame ends with exactly those
/// bytes, whatever their length, not with an ABI word.
contract ByteExactReturn {
    error Nope(uint256 code);

    /// The word at offset 0 starts `ff 00 a5 00 fe`; `return(1, 3)` sends exactly `00 a5 00`.
    function slice() external pure {
        assembly {
            mstore(0, 0xff00a500fe000000000000000000000000000000000000000000000000000000)
            return(1, 3)
        }
    }

    /// The ordinary word return: the whole 32 bytes at offset 0 (the pre-existing fast path).
    function whole() external pure returns (uint256) {
        assembly {
            mstore(0, 0xff00a500fe000000000000000000000000000000000000000000000000000000)
            return(0, 32)
        }
    }

    /// Zero length inside the written word: an empty success, not the bytes around it.
    function empty() external pure {
        assembly {
            mstore(0, 0xff00a500fe000000000000000000000000000000000000000000000000000000)
            return(4, 0)
        }
    }

    /// A slice that crosses two initialized words: two bytes of each.
    function across() external pure {
        assembly {
            mstore(0, 0x1111111111111111111111111111111111111111111111111111111111111111)
            mstore(32, 0x2222222222222222222222222222222222222222222222222222222222222222)
            return(30, 4)
        }
    }

    /// The ordinary revert control: a custom error, not a raw return.
    function fail() external pure {
        revert Nope(7);
    }
}
