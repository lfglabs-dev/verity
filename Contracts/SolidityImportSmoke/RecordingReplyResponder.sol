// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Differential mock, compiled by solc only (never imported). Constructor-only configuration;
// every runtime call enters the payable fallback, which answers with a configured raw reply of
// at most 256 bytes: the first `length` bytes of eight stored words, returned or reverted with
// as they are, not ABI-encoded by the contract. That lets a campaign answer a typed call with
// any well-formed or malformed return data of its choosing.
// Slots: 0 flags (bit 0: the answer reverts; bit 1: a view answer, given without recording
// anything, so a `staticcall` gets it too; bit 2: a call of exactly four calldata bytes is a view
// answer holding the call counter as one word), 1 reply length, 2..9 reply words, 10 call counter,
// 11 calldata size, 12..15 first four calldata words, 16 `callvalue()`. A recording answer that
// reverts rolls the records and the value transfer back; under `staticcall` it halts.
contract RecordingReplyResponder {
    uint256 private flags;
    uint256 private length;
    uint256[8] private reply;
    uint256 private calls;
    uint256 private size;
    bytes32[4] private words;
    uint256 private lastValue;

    constructor(uint256 f, uint256 n, uint256[8] memory r) {
        require(n <= 256);
        flags = f;
        length = n;
        reply = r;
    }

    fallback() external payable {
        uint256 f = flags;
        uint256 n = length;
        if (f & 4 != 0 && msg.data.length == 4) {
            uint256 answered = calls;
            assembly ("memory-safe") {
                mstore(0, answered)
                return(0, 32)
            }
        }
        if (f & 2 == 0) {
            calls += 1;
            assembly ("memory-safe") {
                sstore(size.slot, calldatasize())
                sstore(add(words.slot, 0), calldataload(0))
                sstore(add(words.slot, 1), calldataload(32))
                sstore(add(words.slot, 2), calldataload(64))
                sstore(add(words.slot, 3), calldataload(96))
                sstore(lastValue.slot, callvalue())
            }
        }
        uint256[8] memory r = reply;
        assembly ("memory-safe") {
            if and(f, 1) { revert(r, n) }
            return(r, n)
        }
    }
}
