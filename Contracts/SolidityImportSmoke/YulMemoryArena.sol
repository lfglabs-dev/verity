// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

type ArenaNodeRef is uint256;
type RelocEntryRef is uint256;

/// Generic synthetic fixture exercising inline-assembly scratch memory arena operations,
/// dynamic arena pointers, mod-32 / even alignment, 1-bit pointer tagging, unaligned
/// big-endian word overlap, `calldatasize()`, and `calldatacopy(ptr, calldatasize(), len)`
/// zero-fill over reused dirty arena regions (`Refs #3045`, `Refs #2620`).
contract ScratchArenaFixture {
    error ZeroAllocation();

    struct ArenaFrame {
        ArenaNodeRef root;
        RelocEntryRef relocs;
        uint256 relocCount;
        uint256 accumulator;
    }

    uint256 public committedDigest;
    uint256 public committedCount;
    mapping(uint256 => uint256) public storedRecords;

    function scratchStart() internal pure returns (uint256 ptr) {
        assembly ("memory-safe") {
            ptr := mload(0x40)
        }
    }

    function resetScratch(uint256 ptr) internal pure {
        assembly ("memory-safe") {
            mstore(0x40, ptr)
        }
    }

    function allocWords(uint256 n) internal pure returns (uint256 ptr) {
        assembly ("memory-safe") {
            ptr := mload(0x40)
            mstore(0x40, add(ptr, shl(5, n)))
        }
    }

    function allocBytesUnaligned(uint256 byteLen) internal pure returns (uint256 ptr) {
        assembly ("memory-safe") {
            ptr := mload(0x40)
            mstore(0x40, add(ptr, byteLen))
        }
    }

    function alignEven() internal pure {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(0x40, add(ptr, and(ptr, 1)))
        }
    }

    function alignWord() internal pure {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(0x40, and(add(ptr, 0x1f), not(0x1f)))
        }
    }

    function readWord(uint256 base, uint256 offset) private pure returns (uint256 v) {
        assembly ("memory-safe") {
            v := mload(add(base, offset))
        }
    }

    function readDirect(uint256 ptr) private pure returns (uint256 v) {
        assembly ("memory-safe") {
            v := mload(ptr)
        }
    }

    function writeWord(uint256 base, uint256 offset, uint256 v) private pure {
        assembly ("memory-safe") {
            mstore(add(base, offset), v)
        }
    }

    function writeDirect(uint256 ptr, uint256 v) private pure {
        assembly ("memory-safe") {
            mstore(ptr, v)
        }
    }

    function allocNode() internal pure returns (uint256 node) {
        assembly ("memory-safe") {
            node := mload(0x40)
            mstore(0x40, add(node, 0x180))
            calldatacopy(node, calldatasize(), 0x180)
        }
    }

    function allocZeroedWords(uint256 n) internal pure returns (uint256 blockPtr) {
        assembly ("memory-safe") {
            blockPtr := mload(0x40)
            let len := shl(5, n)
            mstore(0x40, add(blockPtr, len))
            let cds := calldatasize()
            calldatacopy(blockPtr, cds, len)
        }
    }

    function rawCalldataSize() internal pure returns (uint256 sz) {
        assembly ("memory-safe") {
            sz := calldatasize()
        }
    }

    function pushReloc(
        RelocEntryRef head,
        uint256 targetAddr,
        uint256 newValue
    ) internal pure returns (RelocEntryRef nextHead) {
        uint256 entry = allocWords(3);
        writeDirect(entry, targetAddr);
        writeWord(entry, 0x20, newValue);
        writeWord(entry, 0x40, RelocEntryRef.unwrap(head));
        nextHead = RelocEntryRef.wrap(entry);
    }

    function readReloc(RelocEntryRef e)
        internal
        pure
        returns (uint256 targetAddr, uint256 newValue, RelocEntryRef nextEntry)
    {
        uint256 raw = RelocEntryRef.unwrap(e);
        targetAddr = readDirect(raw);
        newValue = readWord(raw, 0x20);
        nextEntry = RelocEntryRef.wrap(readWord(raw, 0x40));
    }

    /// 1. Non-null & base pointer invariants (`allocNode() >= 0x80 != 0`, even & 32-byte aligned,
    ///    exact 0x180 stride, and reset restores the exact start pointer).
    function probePointerInvariants(uint256 words) external pure returns (uint256 packed) {
        if (words == 0 || words > 16) revert ZeroAllocation();
        uint256 s0 = scratchStart();
        uint256 n0 = allocNode();
        uint256 n1 = allocWords(words);
        uint256 afterAlloc = scratchStart();
        resetScratch(s0);
        uint256 s1 = scratchStart();
        bool nonZero = (s0 != 0) && (n0 != 0) && (n1 > n0);
        bool aligned = ((s0 & 0x1f) == 0) && ((n0 & 1) == 0);
        bool exactDeltas = (n0 == s0) && (n1 - n0 == 0x180) && (afterAlloc - n1 == (words << 5)) && (s1 == s0);
        packed = (nonZero ? 1 : 0) | ((aligned ? 1 : 0) << 1) | ((exactDeltas ? 1 : 0) << 2);
    }

    /// 2. Dirty-arena reuse check:
    ///    - Writes non-zero words across an `allocNode()` 0x180-byte region;
    ///    - Resets `0x40` with `resetScratch(saved)` and verifies raw `allocWords(12)` still observes
    ///      the dirty bytes in linear memory;
    ///    - Resets `0x40` again and re-runs `allocNode()` (`calldatacopy(node, calldatasize(), 0x180)`),
    ///      proving every previously dirty word is zeroed back to 0!
    function dirtyArenaReuseProbe(uint256 seedA, uint256 seedB)
        external
        pure
        returns (uint256 staleObserved, uint256 clearedObserved)
    {
        uint256 saved = scratchStart();
        uint256 first = allocNode();
        uint256 dirty0 = seedA | 0xdeadbeef01;
        uint256 dirty5 = seedB | 0xcafebabe02;
        uint256 dirty11 = (seedA ^ seedB) | 0x1234567803;
        writeWord(first, 0x00, dirty0);
        writeWord(first, 0xa0, dirty5);
        writeWord(first, 0x160, dirty11);

        // Rewind 0x40 and allocate WITHOUT zero-fill: linear memory still holds dirty words.
        resetScratch(saved);
        uint256 rawReused = allocWords(12);
        staleObserved = readWord(rawReused, 0x00) ^ readWord(rawReused, 0xa0) ^ readWord(rawReused, 0x160);

        // Rewind 0x40 again and allocate WITH `calldatacopy(node, calldatasize(), 0x180)`:
        // all 12 words in `[reused, reused + 0x180)` must now read 0.
        resetScratch(saved);
        uint256 zeroedReused = allocNode();
        clearedObserved =
            readWord(zeroedReused, 0x00) |
            readWord(zeroedReused, 0x20) |
            readWord(zeroedReused, 0xa0) |
            readWord(zeroedReused, 0x160) |
            (zeroedReused - first);
        resetScratch(saved);
    }

    /// 3. Odd-byte bump + `add(ptr, and(ptr, 1))` even alignment + 1-bit LSB pointer tagging +
    ///    32-byte word alignment `and(add(ptr, 0x1f), not(0x1f))`.
    function evenAlignAndTagProbe(uint256 valA, uint256 valB, bool tagBit)
        external
        pure
        returns (uint256 loadedSum, uint256 lowBitsReport)
    {
        uint256 saved = scratchStart();
        uint256 oddBlock = allocBytesUnaligned(5);
        writeDirect(oddBlock, valA);
        uint256 unalignedPos = scratchStart(); // odd: `saved + 5`
        alignEven();
        uint256 evenPtr = allocWords(1); // `saved + 6` (even, not 32-byte aligned!)
        writeDirect(evenPtr, valB);

        uint256 packedRef = evenPtr | (tagBit ? 1 : 0);
        uint256 extractedTag = packedRef & 1;
        uint256 untaggedPtr;
        assembly ("memory-safe") {
            untaggedPtr := and(packedRef, not(1))
        }
        alignWord();
        uint256 wordAlignedAfter = scratchStart();

        // Note: writing `evenPtr` at `saved + 6` overwrote bytes `6..37`, leaving bytes `0..5`
        // of `oddBlock` intact (`valA`'s top 6 bytes)! Read `untaggedPtr` (`valB`) and top byte of `oddBlock`.
        uint256 topSixMask = 0xffffffffffff0000000000000000000000000000000000000000000000000000;
        loadedSum = (readDirect(oddBlock) & topSixMask) ^ readDirect(untaggedPtr);
        lowBitsReport =
            ((unalignedPos & 1) << 8) |
            ((evenPtr & 1) << 4) |
            ((wordAlignedAfter & 0x1f) << 1) |
            extractedTag;
        resetScratch(saved);
    }

    /// 4. Byte-exact unaligned big-endian `mload` / `mstore` word overlap (`mstore(ptr, w0);
    ///    mstore(add(ptr, 0x20), w1); mload(add(ptr, byteShift))`).
    function unalignedOverlapProbe(uint256 w0, uint256 w1, uint256 byteShift)
        external
        pure
        returns (uint256 overlapped)
    {
        uint256 shift = (byteShift % 31) + 1;
        uint256 saved = scratchStart();
        uint256 buf = allocZeroedWords(3);
        writeWord(buf, 0x00, w0);
        writeWord(buf, 0x20, w1);
        overlapped = readWord(buf, shift);
        resetScratch(saved);
    }

    /// 5. Multi-node in-memory tree + linked relocation list + `ArenaFrame memory` struct +
    ///    explicit arena stack + storage commit + scratch reset.
    function executeArenaBatch(uint256 key, uint256 baseVal, uint256 deltaA, uint256 deltaB)
        external
        returns (uint256 finalRootVal)
    {
        uint256 saved = scratchStart();

        ArenaNodeRef rootNode = ArenaNodeRef.wrap(allocNode());
        uint256 lPtr = allocNode();
        uint256 combined;
        {
            uint256 rPtr = ArenaNodeRef.unwrap(rootNode);
            uint256 rgPtr = allocNode();

            // Layout per node: 0x00 = key, 0x20 = value, 0x40 = leftChild, 0x60 = rightChild, 0x80 = dirtyZeroCheck
            writeWord(rPtr, 0x00, key);
            writeWord(rPtr, 0x20, baseVal);
            writeWord(rPtr, 0x40, lPtr);
            writeWord(rPtr, 0x60, rgPtr);

            writeWord(lPtr, 0x00, key + 1);
            writeWord(lPtr, 0x20, deltaA);
            writeWord(rgPtr, 0x00, key + 2);
            writeWord(rgPtr, 0x20, deltaB);

            // Explicit 2-slot traversal stack in arena memory
            uint256 stackPtr = allocWords(2);
            writeWord(stackPtr, 0x00, readWord(rPtr, 0x40));
            writeWord(stackPtr, 0x20, readWord(rPtr, 0x60));
            unchecked {
                combined =
                    baseVal +
                    readWord(readWord(stackPtr, 0x00), 0x20) +
                    (readWord(readWord(stackPtr, 0x20), 0x20) * 3);
            }
        }

        ArenaFrame memory frame = ArenaFrame({
            root: rootNode,
            relocs: RelocEntryRef.wrap(0),
            relocCount: 0,
            accumulator: readWord(ArenaNodeRef.unwrap(rootNode), 0x80)
        });

        // Queue two deferred writes in the arena relocation list and apply them
        {
            RelocEntryRef head = frame.relocs;
            head = pushReloc(head, lPtr + 0x20, deltaA ^ 0x55);
            head = pushReloc(head, ArenaNodeRef.unwrap(rootNode) + 0x20, combined);
            frame.relocs = head;
            frame.relocCount = 2;
        }

        RelocEntryRef cur = frame.relocs;
        for (uint256 i = 0; i < 2; i++) {
            if (RelocEntryRef.unwrap(cur) != 0) {
                uint256 dest;
                uint256 rawVal;
                (dest, rawVal, cur) = readReloc(cur);
                writeDirect(dest, rawVal);
            }
        }

        // Verify updated arena values and untouched zero-initialized tail slot
        finalRootVal = readWord(ArenaNodeRef.unwrap(frame.root), 0x20) ^ readWord(lPtr, 0x20) ^ frame.accumulator;

        resetScratch(saved);

        storedRecords[key] = finalRootVal;
        committedDigest = finalRootVal;
        unchecked {
            committedCount = committedCount + 1;
        }
    }

    /// 6. Direct `calldatasize()` Yul builtin + dynamic zero-fill block probe.
    function calldataSizeAndZeroBlockProbe(uint256 extraWords) external pure returns (uint256) {
        uint256 count = (extraWords % 4) + 1;
        uint256 saved = scratchStart();
        uint256 dirty = allocWords(count);
        for (uint256 i = 0; i < count; i++) {
            writeWord(dirty, i << 5, 0xff00ff00 + i);
        }
        resetScratch(saved);
        uint256 clean = allocZeroedWords(count);
        uint256 acc = 0;
        for (uint256 i = 0; i < count; i++) {
            acc = acc | readWord(clean, i << 5);
        }
        resetScratch(saved);
        return (rawCalldataSize() << 8) | acc;
    }

    /// 7. Bounded Yul `for` loop with `break` inside a scratch-arena block: allocates and zero-fills
    ///    4 words before the loop, writes each iteration's word, breaks early when `i == stopAt`
    ///    (skipping the remainder of `body` and `post`), restores `0x40` after the loop, and checks
    ///    that the restored free-memory pointer equals the saved base (`fpDelta == 0`).
    function arenaLoopBreakProbe(uint256 stopAt, uint256 seedVal)
        external
        pure
        returns (uint256 acc, uint256 completed, uint256 tailWord)
    {
        uint256 fpDelta;
        assembly ("memory-safe") {
            let saved := mload(0x40)
            calldatacopy(saved, calldatasize(), 0x80)
            mstore(0x40, add(saved, 0x80))
            let i := 0
            for { let mask := 0x0f } mask {
                mask := shr(1, mask)
                i := add(i, 1)
            } {
                mstore(add(saved, shl(5, and(i, 3))), add(seedVal, i))
                if eq(i, stopAt) { break }
                acc := xor(acc, mload(add(saved, shl(5, and(i, 3)))))
                completed := add(completed, 1)
            }
            mstore(0x40, saved)
            fpDelta := sub(mload(0x40), saved)
            tailWord := mload(add(saved, 0x60))
        }
        completed = (completed << 8) | fpDelta;
    }
}
