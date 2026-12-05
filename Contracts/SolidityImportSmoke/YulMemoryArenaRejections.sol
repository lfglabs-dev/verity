// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Located fail-closed rejection fixtures for inline-assembly scratch memory arena (#3045).
contract YulMemoryArenaRejections {
    struct LocalBox {
        uint256 a;
        uint256 b;
    }

    function _alloc(uint256 words) internal pure returns (uint256 ptr) {
        assembly ("memory-safe") {
            ptr := mload(0x40)
            mstore(0x40, add(ptr, shl(5, words)))
        }
    }

    // 1. Mutating the 0x60 zero slot without restoring it to zero.
    function zeroSlotClobbered(uint256 x) external pure returns (uint256 out) {
        assembly {
            mstore(0x60, x)
            out := x
        }
    }

    // 2. Combining raw arena operations with a `bytes memory` (`abi.encode`) allocation.
    function mixedWithBytesEncode(uint256 x) external pure returns (uint256) {
        uint256 p = _alloc(1);
        bytes memory encoded = abi.encode(x);
        assembly ("memory-safe") {
            mstore(p, x)
        }
        return uint256(keccak256(encoded));
    }

    // 3. Combining raw arena operations with a dynamic `uint256[] memory` allocation.
    function mixedWithDynamicArray(uint256 x) external pure returns (uint256) {
        uint256[] memory xs = new uint256[](2);
        xs[0] = x;
        uint256 p = _alloc(1);
        assembly ("memory-safe") {
            mstore(p, x)
        }
        return xs[0];
    }

    // 4. `calldatacopy` from a non-`calldatasize()` offset into arena memory.
    function calldatacopyNonZeroFill(uint256 srcOff) external pure returns (uint256 v) {
        uint256 p = _alloc(1);
        assembly ("memory-safe") {
            calldatacopy(p, srcOff, 0x20)
            v := mload(p)
        }
    }

    // 5. Computed `mstore` to a non-arena scalar local (`p = 0x80`).
    function forgedHeapPointerWrite(uint256 x) external pure returns (uint256) {
        uint256 p = 0x80;
        assembly ("memory-safe") {
            mstore(p, x)
        }
        return x;
    }

    // 6. Dereferencing an unseeded local before assigning an arena pointer to it.
    function useBeforeAlloc(uint256 x) external pure returns (uint256 v) {
        uint256 p;
        assembly ("memory-safe") {
            mstore(p, x)
        }
        p = _alloc(1);
        assembly ("memory-safe") {
            v := mload(p)
        }
    }

    // 7. Leaking a raw `0x40` address numerically from a function with a `Struct memory` local.
    function leakRawPointerWithStruct(uint256 x) external pure returns (uint256) {
        LocalBox memory box = LocalBox({ a: x, b: x + 1 });
        uint256 p = _alloc(1);
        return p + box.a;
    }

    event ArenaLogged(uint256 indexed val);
    mapping(uint256 => uint256) records;

    function _readDirect(uint256 ptr) private pure returns (uint256 v) {
        assembly ("memory-safe") {
            v := mload(ptr)
        }
    }

    function _writeDirect(uint256 ptr, uint256 v) private pure {
        assembly ("memory-safe") {
            mstore(ptr, v)
        }
    }

    function _writeAndReturn(uint256 ptr, uint256 v) private pure returns (uint256) {
        assembly ("memory-safe") {
            mstore(ptr, v)
        }
        return v;
    }

    function _allocZeroed() private pure returns (uint256 node) {
        assembly ("memory-safe") {
            node := mload(0x40)
            mstore(0x40, add(node, 0x20))
            calldatacopy(node, calldatasize(), 0x20)
        }
    }

    // 8. Combining scratch-arena operations with Solidity event emission (`Stmt.emit`).
    function mixedWithEvent(uint256 x) external returns (uint256) {
        uint256 p = _alloc(1);
        _writeDirect(p, x);
        emit ArenaLogged(x);
        return _readDirect(p);
    }

    // 9. Leaking a raw `0x40` address unconditionally (without `Struct memory` locals),
    //    through an arena memory write/read round-trip, or via non-affine pointer arithmetic.
    function leakRawPointerThroughMemory() external pure returns (uint256) {
        uint256 slot = _alloc(1);
        uint256 child = _alloc(1);
        _writeDirect(slot, child);
        return _readDirect(slot);
    }

    function nonAffinePointerCancel() external pure returns (uint256) {
        uint256 p = _alloc(1);
        unchecked {
            return (p + p) - p;
        }
    }

    // 10. Dereferencing a conditionally seeded local (`may` vs `must` non-null).
    function maySeededConditionalDeref(bool cond) external pure returns (uint256 v) {
        uint256 p;
        if (cond) {
            p = _alloc(1);
        }
        assembly ("memory-safe") {
            v := mload(p)
        }
    }

    // 11. Dereferencing an unpopulated zero-filled arena slot as if it held a non-null pointer.
    function unpopulatedZeroedSlotDeref() external pure returns (uint256) {
        uint256 node = _allocZeroed();
        uint256 ptr = _readDirect(node);
        return _readDirect(ptr);
    }

    // 12. Sibling evaluation-order hazards across value-argument inline-assembly helpers.
    function siblingBinaryArenaHazard(uint256 x) external pure returns (uint256) {
        uint256 p = _allocZeroed();
        unchecked {
            return _readDirect(p) + _writeAndReturn(p, x);
        }
    }

    function siblingMappingWriteArenaHazard(uint256 x) external {
        uint256 p = _allocZeroed();
        records[_readDirect(p)] = _writeAndReturn(p, x);
    }

    function _scratchStart() private pure returns (uint256 ptr) {
        assembly ("memory-safe") {
            ptr := mload(0x40)
        }
    }

    function _resetScratch(uint256 ptr) private pure {
        assembly ("memory-safe") {
            mstore(0x40, ptr)
        }
    }

    // 13. Pointer subtraction across an intermediate scalarized `Struct memory` allocation.
    function structEpochPointerDelta(uint256 x) external pure returns (uint256) {
        uint256 p1 = _scratchStart();
        LocalBox memory box = LocalBox({ a: x, b: x + 1 });
        uint256 p2 = _scratchStart();
        return (p2 - p1) + box.a + box.b;
    }

    // 14. Reading a scalarized `Struct memory` local after resetting `0x40` across its allocation.
    function structReadAfterRewind(uint256 x) external pure returns (uint256) {
        uint256 saved = _scratchStart();
        LocalBox memory box = LocalBox({ a: x, b: x + 1 });
        _resetScratch(saved);
        uint256 p = _alloc(2);
        _writeDirect(p, 0xdeadbeef);
        return box.a + box.b;
    }

    // 15. Forging an arena pointer by overwriting a pointer slot through an unbumped `0x40` alias.
    function unbumpedOriginOverlapForge() external pure returns (uint256) {
        uint256 a = _scratchStart();
        uint256 b = _alloc(2);
        _writeDirect(b, b + 0x20);
        _writeDirect(a, 0x60);
        uint256 forged = _readDirect(b);
        _writeDirect(forged, 1);
        return _readDirect(b);
    }

    // 16. Negative/wrapping mod-2^256 arena offset (`sub(0, 0x20)`) and unbounded zero-fill length.
    function negativeWrapOffsetWrite(uint256 x) external pure returns (uint256) {
        uint256 p = _alloc(1);
        assembly ("memory-safe") {
            let neg32 := sub(0, 0x20)
            mstore(add(p, neg32), x)
        }
        return x;
    }

    function unboundedArenaZeroFill(uint256 len) external pure returns (uint256 v) {
        uint256 p = _alloc(1);
        assembly ("memory-safe") {
            calldatacopy(p, calldatasize(), len)
            v := mload(p)
        }
    }

    using ArenaReceiverOps for uint256;

    // 17. Legacy `using ... for` receiver vs argument evaluation-order hazard on arena memory.
    function legacyUsingReceiverArenaHazard(uint256 x) external pure returns (uint256) {
        uint256 p = _allocZeroed();
        return _readDirect(p).combineWords(_writeAndReturn(p, x));
    }

    // 18. Reading `mload(0x40)` after a partial literal `mstore(0x28, 1)` dirtied `[0x40, 0x48)`.
    function partialFreePtrOverlapRead() external pure returns (uint256 v) {
        assembly {
            mstore(0x28, 1)
            let p := mload(0x40)
            mstore(0x40, add(p, 0x20))
            v := mload(p)
        }
    }

    // 19. Downward-rounding alignment mask `and(add(p, 1), not(0x1f))` rewinding `0x40` into a pointer slot.
    function downwardAlignRewindForge() external pure returns (uint256) {
        uint256 p = _alloc(2);
        _writeDirect(p + 0x20, p);
        assembly ("memory-safe") {
            let cur := mload(0x40)
            mstore(0x40, and(add(cur, 1), not(0x1f)))
        }
        uint256 q = _alloc(1);
        _writeDirect(q, 0x60);
        uint256 forged = _readDirect(p + 0x20);
        return _readDirect(forged);
    }

    // 20. Reassigning a pre-declared `Struct memory` local after `_scratchStart()`, resetting `0x40`, and reading it.
    function reassignedStructReadAfterRewind(uint256 x) external pure returns (uint256) {
        LocalBox memory box;
        uint256 saved = _scratchStart();
        box = LocalBox({ a: x, b: x + 1 });
        _resetScratch(saved);
        uint256 p = _alloc(2);
        _writeDirect(p, 0xdeadbeef);
        return box.a + box.b;
    }

    // 21. Pointer subtraction across `delete box` on a `Struct memory` local (which allocates at `0x40` in solc).
    function deleteStructEpochPointerDelta() external pure returns (uint256) {
        LocalBox memory box = LocalBox({ a: 1, b: 2 });
        uint256 p1 = _scratchStart();
        delete box;
        uint256 p2 = _scratchStart();
        return (p2 - p1) + box.a;
    }

    function _allocStructSum(uint256 x) private pure returns (uint256) {
        LocalBox memory box = LocalBox({ a: x, b: x + 1 });
        return box.a + box.b;
    }

    // 22. Write-after-write (`WAW`) and `Struct memory`-allocating sibling evaluation-order hazards.
    function siblingWriteAfterWriteHazard(uint256 x) external pure returns (uint256) {
        uint256 p = _allocZeroed();
        return _writeAndReturn(p, x).combineWords(_writeAndReturn(p, x + 1));
    }

    function siblingStructAllocMappingHazard(uint256 x) external {
        uint256 p1 = _scratchStart();
        records[_scratchStart() - p1] = _allocStructSum(x);
    }

    // 23. Inline constant array literal `[c0, c1][idx]` mixed with scratch-arena operations.
    function mixedWithInlineConstantArray(uint256 idx) external pure returns (uint256) {
        uint256 p = _alloc(1);
        uint256 elem = [uint256(111), 222][idx];
        _writeDirect(p, elem);
        return _readDirect(p);
    }

    function _resetAndReadStructParam(uint256 saved, LocalBox memory box) private pure returns (uint256) {
        _resetScratch(saved);
        uint256 p = _alloc(2);
        _writeDirect(p, 0xdeadbeef);
        return box.a + box.b;
    }

    // 24. Passing a post-arena `Struct memory` local to an internal helper that resets `0x40` and reads it.
    function helperStructParamReadAfterRewind(uint256 x) external pure returns (uint256) {
        uint256 saved = _scratchStart();
        LocalBox memory box = LocalBox({ a: x, b: x + 1 });
        return _resetAndReadStructParam(saved, box);
    }

    struct OuterBox {
        LocalBox inner;
        uint256 tag;
    }

    // 25. Unbounded scalar addend wrapping `(q + guess) mod 2^256` to probe raw `0x40` value.
    function unboundedAddendPointerWrapLeak(uint256 guess) external pure returns (uint256) {
        LocalBox memory box = LocalBox({ a: 1, b: 2 });
        uint256 q = _scratchStart();
        unchecked {
            return ((q + guess) == 0 ? 1 : 0) + box.a;
        }
    }

    // 26. Pointer subtraction across `delete outer.inner` on a nested `Struct memory` member.
    function nestedStructDeleteEpochDelta() external pure returns (uint256) {
        OuterBox memory outer = OuterBox({ inner: LocalBox({ a: 1, b: 2 }), tag: 3 });
        uint256 p1 = _scratchStart();
        delete outer.inner;
        uint256 p2 = _scratchStart();
        return (p2 - p1) + outer.inner.a;
    }

    // 27. Reading `outer.inner` after `delete outer.inner` and resetting `0x40` across that allocation.
    function nestedStructDeleteReadAfterRewind() external pure returns (uint256) {
        OuterBox memory outer = OuterBox({ inner: LocalBox({ a: 1, b: 2 }), tag: 3 });
        uint256 saved = _scratchStart();
        delete outer.inner;
        _resetScratch(saved);
        uint256 p = _alloc(2);
        _writeDirect(p, 0xdeadbeef);
        return outer.inner.a;
    }

    // 28. Arena read inside `Struct(...)` constructor argument followed by rewind (`via-IR` allocates post-args).
    function structCtorArgArenaRewind(uint256 x) external pure returns (uint256) {
        uint256 s;
        LocalBox memory box = LocalBox(x, s = _scratchStart());
        _resetScratch(s);
        uint256 p = _alloc(2);
        _writeDirect(p, 0xdeadbeef);
        return box.a;
    }

    // 29. Genuinely dirty `0x40` (non-arena write) before conditional `break` with restore skipped in `body`.
    function breakSkipsDirtyFreePtrRestoreInBody(uint256 stopAt) external pure returns (uint256 out) {
        assembly {
            let fp := mload(0x40)
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                mstore(0x40, 0x1234)
                if eq(i, stopAt) { break }
                mstore(0x40, fp)
            }
            out := stopAt
        }
    }

    // 30. Genuinely dirty `0x40` (non-arena write) in `body` before `break` with restore only in `post`.
    function breakSkipsDirtyFreePtrRestoreInPost(uint256 stopAt) external pure returns (uint256 out) {
        assembly {
            let fp := mload(0x40)
            for { let i := 0 } lt(i, 4) {
                mstore(0x40, fp)
                i := add(i, 1)
            } {
                mstore(0x40, 0x1234)
                if eq(i, stopAt) { break }
            }
            out := stopAt
        }
    }

    // 31. Non-must-initialized arena pointer: nulled before conditional `break`, reassigned only after `break`.
    function breakLeavesArenaPtrUninitialized(uint256 stopAt) external pure returns (uint256 out) {
        assembly ("memory-safe") {
            let fp := mload(0x40)
            mstore(0x40, add(fp, 0x40))
            let ptr := fp
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                ptr := 0
                if eq(i, stopAt) { break }
                ptr := add(fp, 0x20)
            }
            out := mload(ptr)
            mstore(0x40, fp)
        }
    }

    // 32. Boundary control: modeled arena `0x40` bump whose restore is skipped by `break` cannot coexist
    //     with high-level memory (`abi.encode`) that could observe the leaked free-memory pointer.
    function breakModeledBumpLeakedToHighLevelMemory(uint256 stopAt) external pure returns (uint256) {
        assembly ("memory-safe") {
            let fp := mload(0x40)
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                mstore(0x40, add(fp, 0x40))
                if eq(i, stopAt) { break }
                mstore(0x40, fp)
            }
        }
        bytes memory buf = abi.encode(stopAt);
        return buf.length;
    }

    // 33. Genuinely dirty `0x40` (non-arena write) in `body` before `continue` with restore only in `post`.
    function continueDirtyFreePtrRestoreInPost(uint256 skipAt) external pure returns (uint256 out) {
        assembly {
            let fp := mload(0x40)
            for { let i := 0 } lt(i, 4) {
                mstore(0x40, fp)
                i := add(i, 1)
            } {
                mstore(0x40, 0x1234)
                if eq(i, skipAt) { continue }
            }
            out := skipAt
        }
    }

    // 34. Non-must-initialized arena pointer: nulled before conditional `continue`, reassigned only after `continue`.
    function continueLeavesArenaPtrUninitialized(uint256 skipAt) external pure returns (uint256 out) {
        assembly ("memory-safe") {
            let fp := mload(0x40)
            mstore(0x40, add(fp, 0x40))
            let ptr := fp
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                ptr := 0
                if eq(i, skipAt) { continue }
                ptr := add(fp, 0x20)
            }
            out := mload(ptr)
            mstore(0x40, fp)
        }
    }

    // 35. `post` dereferences an arena pointer nulled before conditional `continue` whose reassignment is skipped.
    function continueSkipsPtrInitReadInPost(uint256 skipAt) external pure returns (uint256 out) {
        assembly ("memory-safe") {
            let fp := mload(0x40)
            mstore(0x40, add(fp, 0x40))
            let ptr := fp
            for { let i := 0 } lt(i, 4) {
                out := add(out, mload(ptr))
                i := add(i, 1)
            } {
                ptr := 0
                if eq(i, skipAt) { continue }
                ptr := add(fp, 0x20)
            }
            mstore(0x40, fp)
        }
    }

    // 36. `post` loads a pointer from an arena memory slot whose `mstore` initialization a taken `continue` skips.
    function continueSkipsPtrSlotInitReadInPost(uint256 skipAt) external pure returns (uint256 out) {
        assembly ("memory-safe") {
            let fp := mload(0x40)
            mstore(0x40, add(fp, 0x60))
            calldatacopy(fp, calldatasize(), 0x20)
            let target := add(fp, 0x20)
            for { let i := 0 } lt(i, 4) {
                let p := mload(fp)
                out := add(out, mload(p))
                i := add(i, 1)
            } {
                if eq(i, skipAt) { continue }
                mstore(fp, target)
            }
        }
    }

    // 37. Boundary control: modeled arena `0x40` bump whose restore is skipped by `continue` cannot coexist
    //     with high-level memory (`abi.encode`) that could observe the leaked free-memory pointer.
    function continueModeledBumpLeakedToHighLevelMemory(uint256 skipAt) external pure returns (uint256) {
        assembly ("memory-safe") {
            let fp := mload(0x40)
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                mstore(0x40, add(fp, 0x40))
                if eq(i, skipAt) { continue }
                mstore(0x40, fp)
            }
        }
        bytes memory buf = abi.encode(skipAt);
        return buf.length;
    }
}

library ArenaReceiverOps {
    function combineWords(uint256 a, uint256 b) internal pure returns (uint256) {
        unchecked {
            return (a << 8) ^ b;
        }
    }
}
