// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Differential mock, compiled by solc only (never imported). Constructor-only
// configuration; every runtime call enters the fallback. Writes up to four
// 32-byte words into fresh memory at 0x80..0xff (word3 XORed with
// calldataFold & mask) and returns or reverts `length` bytes, so a dynamic
// `address[]` return's ABI head, length, elements, truncation, dirty words,
// Panic(0x41) allocation limits, revert forwarding and calldata folding are
// observable across A/B/C.
contract FourWordStaticOracle {
    uint256 private word0;
    uint256 private word1;
    uint256 private word2;
    uint256 private word3;
    bool private failed;
    uint256 private length;
    uint256 private mask;

    constructor(uint256 w0, uint256 w1, uint256 w2, uint256 w3, bool f, uint256 n, uint256 m) {
        word0 = w0;
        word1 = w1;
        word2 = w2;
        word3 = w3;
        failed = f;
        length = n;
        mask = m;
    }

    fallback() external {
        uint256 w0 = word0;
        uint256 w1 = word1;
        uint256 w2 = word2;
        uint256 w3 = word3;
        bool f = failed;
        uint256 n = length;
        uint256 m = mask;
        assembly ("memory-safe") {
            let size := calldatasize()
            let acc := add(mul(size, 31), shr(224, calldataload(0)))
            for { let offset := 4 } lt(offset, size) { offset := add(offset, 32) } {
                acc := add(mul(acc, 31), calldataload(offset))
            }
            mstore(0x80, w0)
            mstore(0xa0, w1)
            mstore(0xc0, w2)
            mstore(0xe0, xor(w3, and(acc, m)))
            if f { revert(0x80, n) }
            return(0x80, n)
        }
    }
}
