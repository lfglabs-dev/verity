// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract GeneralWhileAndHelperContinueRejections {
    mapping(bytes32 => bytes32) private links;

    function _isNullKey(bytes32 key) internal pure returns (bool) {
        return key == bytes32(0);
    }

    function continueSkipsProgressRoot(uint256 n, uint256 skipAt) external pure returns (uint256 acc) {
        uint256 i = 0;
        while (i < n) {
            if (i == skipAt) {
                continue;
            }
            acc += i;
            i++;
        }
    }

    function _badHelperContinue(uint256 depth, uint256 skipAt) internal pure returns (uint256 acc) {
        while (depth > 0) {
            if (depth == skipAt) {
                continue;
            }
            --depth;
            acc += depth;
        }
    }

    function continueSkipsProgressHelper(uint256 depth, uint256 skipAt) external pure returns (uint256) {
        return _badHelperContinue(depth, skipAt);
    }

    function uncheckedSentinelWrapDec(uint256 start, uint256 sentinel) external pure returns (uint256 acc) {
        uint256 v = start;
        unchecked {
            while (v != sentinel) {
                acc += v;
                --v;
            }
        }
    }

    function unprovenSentinelInc(uint256 start, uint256 sentinel) external pure returns (uint256 acc) {
        uint256 v = start;
        while (v != sentinel) {
            acc += v;
            ++v;
        }
    }

    function unboundedWhileTrueEmpty() external pure {
        while (true) {}
    }

    function unboundedPointerWhileNegated(bytes32 head) external view returns (uint256 count) {
        bytes32 cur = head;
        while (!_isNullKey(cur)) {
            cur = links[cur];
            unchecked {
                ++count;
            }
        }
    }

    function unboundedPointerCursorFor(bytes32 head) external view returns (uint256 count) {
        for (bytes32 cur = head; cur != bytes32(0); cur = links[cur]) {
            unchecked {
                ++count;
            }
        }
    }

    struct RangeCursor {
        uint256 pos;
        uint256 limit;
    }

    function _cursorExhausted(RangeCursor memory c) internal pure returns (bool) {
        return c.pos >= c.limit;
    }

    function _cursorAdvance(RangeCursor memory c) internal pure {
        unchecked {
            ++c.pos;
        }
    }

    function _pairSum(uint256 a, uint256 b) internal pure returns (uint256) {
        return a + b;
    }

    function whileTrueContinueBeforeExitGuard(uint256 target, uint256 skipVal) external pure returns (uint256 cur) {
        while (true) {
            cur += 1;
            if (cur == skipVal) {
                continue;
            }
            if (cur >= target) {
                break;
            }
        }
    }

    function cursorForContinueSkipsBodyStep(uint256 limit, uint256 skipPos) external pure returns (uint256 iters) {
        for (RangeCursor memory c = RangeCursor({pos: 0, limit: limit}); !_cursorExhausted(c); ++iters) {
            if (c.pos == skipPos) {
                continue;
            }
            _cursorAdvance(c);
        }
    }

    function whileTrueBidirContinueWithSideEffect(uint256 start, uint256 initCoord, uint256 skipVal)
        external
        pure
        returns (uint256 acc)
    {
        bool goDown = initCoord > start;
        uint256 coord = initCoord;
        while (true) {
            if (coord == start) {
                break;
            }
            if (coord == skipVal) {
                acc += 1;
                continue;
            }
            coord = goDown ? coord - 1 : coord + 1;
        }
    }

    function whileTruePhaseAsBound() external pure returns (uint256 cur) {
        uint256 phase = 0;
        while (true) {
            if (phase == 0) {
                phase = 100;
            } else {
                cur += 1;
                if (cur >= phase) {
                    break;
                }
            }
        }
    }

    function uncheckedOrderSwapArrayIndex(uint256 cap, uint256 initIdx, uint256 stopAt)
        external
        pure
        returns (uint256 acc)
    {
        uint256[] memory buf = new uint256[](cap);
        uint256 idx = initIdx;
        unchecked {
            while (idx != stopAt) {
                acc += _pairSum(idx++, buf[idx]);
            }
        }
    }

    struct BoundHolder16 {
        uint16 pos;
    }

    function whileTrueUnprovenPhaseEntry(uint256 phaseInit, uint16 curInit, uint16 start, uint16 target)
        external
        pure
        returns (uint256 acc)
    {
        require(start < target, "range");
        uint256 phase = phaseInit;
        uint16 cur = curInit;
        while (true) {
            if (phase == 0) {
                phase = 1;
                cur = start;
            } else {
                cur += 1;
                acc += 1;
                if (cur == target) {
                    break;
                }
            }
        }
    }

    function cursorForBodyMutatesMember(uint256 limit) external pure returns (uint256 acc) {
        for (RangeCursor memory c = RangeCursor({pos: 0, limit: limit}); c.pos < c.limit; ++c.pos) {
            if (acc < 10) {
                c.pos = 0;
            }
            acc += 1;
        }
    }

    function clobberedStructGuardSentinelInc(uint16 start, uint16 initLimit)
        external
        pure
        returns (uint256 acc)
    {
        BoundHolder16 memory s = BoundHolder16({pos: initLimit});
        uint16 v = start;
        require(v <= s.pos, "le");
        s.pos = 10;
        while (v != s.pos) {
            acc += 1;
            ++v;
        }
    }

    function tupleStructMemberWriteInWhile(uint256 limit) external pure returns (uint256 acc) {
        RangeCursor memory c = RangeCursor({pos: 0, limit: limit});
        uint256 dummy = 0;
        while (c.pos < c.limit) {
            if (acc < 10) {
                (c.pos, dummy) = (0, acc);
            }
            ++c.pos;
            acc += 1;
        }
    }

    function narrowAndBreakWhile(uint256 raw) external pure returns (uint256 acc) {
        uint8 v;
        assembly ("memory-safe") {
            v := raw
        }
        while (true && v != 0) {
            acc += 1;
            if (acc == 3) {
                break;
            }
            v >>= 1;
        }
    }

    uint256 internal constant BIG_CONST = 65540;

    function narrowedConstSentinelWrap() external pure returns (uint256 acc) {
        uint16 v = uint16(BIG_CONST);
        unchecked {
            while (v != 10) {
                acc += 1;
                --v;
            }
        }
    }

    function asmLengthShrinkClobbersGuard(uint16 start) external pure returns (uint256 acc) {
        uint256[] memory arr = new uint256[](10);
        require(start <= arr.length, "le");
        assembly ("memory-safe") {
            mstore(arr, 2)
        }
        uint16 v = start;
        while (v != arr.length) {
            acc += 1;
            ++v;
        }
    }

    function _readNarrowHead(uint8[] memory m, uint256 x) internal pure returns (uint256) {
        return uint256(m[0]) + x;
    }

    function calldataArrayBesidePreDec(uint8[] calldata arr, uint256 d) external pure returns (uint256) {
        return _readNarrowHead(arr, --d);
    }

    function uncheckedContinueTruncated(uint256 start, uint256 sentinel)
        external
        pure
        returns (uint256 acc)
    {
        uint256 v = start;
        while (v != sentinel) {
            acc += 1;
            if (acc == 10) {
                break;
            }
            unchecked {
                --v;
            }
            continue;
        }
    }

    function mixedBranchSentinelTruncated(bool bigStep)
        external
        pure
        returns (uint8 v, uint256 acc)
    {
        v = 0;
        uint8 sentinel = 2;
        unchecked {
            while (v != sentinel) {
                if (bigStep) {
                    v += 3;
                } else {
                    v += 1;
                }
                acc += 1;
            }
        }
    }

    function nestedLoopStaleZeroInit() external pure returns (uint256 acc) {
        uint8 v = 0;
        for (uint256 outer = 0; outer < 2; outer++) {
            uint8 s = outer == 0 ? 10 : 5;
            unchecked {
                while (v != s) {
                    acc += 1;
                    ++v;
                }
            }
        }
    }

    function forInitClobbersGuard() external pure returns (uint256 acc) {
        uint16 limit = 8;
        uint16 v = 8;
        require(v <= limit, "le");
        for (bytes32 cur = bytes32(uint256(--limit)); v != limit; ++v) {
            acc += uint256(cur);
        }
    }

    function _isPastNext(uint256 v, uint256 b) internal pure returns (bool) {
        if (++b == 0) {
            return true;
        }
        return v >= b;
    }

    function negatedHelperParamMutationTruncates(uint256 bound) external pure returns (uint256 acc) {
        uint256 v = 0;
        unchecked {
            while (!_isPastNext(v, bound)) {
                acc += 1;
                ++v;
            }
        }
    }

    function cursorForMutatesStructBound(uint256 initLimit)
        external
        pure
        returns (uint256 i, uint256 acc)
    {
        RangeCursor memory c = RangeCursor({pos: 0, limit: initLimit});
        for (bytes32 cur = bytes32(0); i < c.limit; ++i) {
            if (i == 0) {
                c.limit = 10;
            }
            acc += uint256(cur) + 1;
        }
    }

    function twoPhaseSuffixUncheckedWrap(uint8 start, uint8 sentinel)
        external
        pure
        returns (uint256 acc)
    {
        uint256 phase = 0;
        uint8 cur = 0;
        while (true) {
            if (phase == 0) {
                phase = 1;
                cur = start;
                continue;
            }
            if (cur == sentinel) {
                break;
            }
            unchecked {
                --cur;
                acc += 1;
            }
        }
    }

    function bidirIfBranchUncheckedWrap(uint8 initCoord, uint16 start)
        external
        pure
        returns (uint256 acc)
    {
        uint8 coord = initCoord;
        bool goUp = coord < start;
        while (true) {
            if (coord == start) {
                break;
            }
            if (goUp) {
                unchecked {
                    coord++;
                }
            } else {
                unchecked {
                    coord--;
                }
            }
            unchecked {
                acc += 1;
            }
        }
    }

    function bidirIfSignedInt8() external pure returns (int8 coord, uint256 acc) {
        assembly ("memory-safe") {
            coord := 0x80
        }
        bool goUp = coord < 127;
        while (true) {
            if (coord == 127) {
                break;
            }
            if (goUp) {
                coord++;
            } else {
                coord--;
            }
            acc += 1;
        }
    }

    function truncatingVarStrideWrap(uint16 step) external pure returns (uint256 acc) {
        require(step > 0, "pos");
        uint8 cur = 0;
        while (cur < 10) {
            cur = uint8(cur + step);
            unchecked {
                acc += 1;
            }
        }
    }

    uint16 private storedLimit;
    mapping(uint256 => uint256) private flatMap;

    struct SlotEntry {
        uint256 val;
    }

    function setStoredLimit(uint16 x) external {
        storedLimit = x;
    }

    function delegateCallClobbersLoopGuard(bytes calldata payload, uint16 start)
        external
        returns (uint256 acc)
    {
        uint16 v = start;
        require(v <= storedLimit, "le");
        (bool ok, ) = address(this).delegatecall(payload);
        require(ok, "dc");
        uint16 lim = storedLimit;
        unchecked {
            while (v != lim) {
                acc += 1;
                ++v;
            }
        }
    }

    function _entryPtr(bytes32 slot) internal pure returns (SlotEntry storage r) {
        assembly ("memory-safe") {
            r.slot := slot
        }
    }

    function _readEntryCopy(SlotEntry memory e, uint256 afterInc) internal pure returns (uint256) {
        return e.val * 100 + afterInc;
    }

    function storageToMemoryBesideInc(uint256 k) external returns (uint256) {
        bytes32 slot = keccak256(abi.encode(k, uint256(0)));
        SlotEntry storage p = _entryPtr(slot);
        return _readEntryCopy(p, ++flatMap[k]);
    }

    function hexLiteralDistinctSentinel() external pure returns (uint8 v, uint256 acc) {
        v = uint8(bytes1(hex"ff"));
        require(v <= uint8(bytes1(hex"ff")), "le");
        unchecked {
            while (v != uint8(bytes1(hex"fe"))) {
                acc += 1;
                ++v;
            }
        }
    }

    function customUdvtOperatorGuard() external pure returns (uint8 v, uint256 acc) {
        CustomVal8 a = CustomVal8.wrap(255);
        CustomVal8 b = CustomVal8.wrap(254);
        require(a < b, "lt");
        v = CustomVal8.unwrap(a);
        uint8 s = CustomVal8.unwrap(b);
        unchecked {
            while (v != s) {
                acc += 1;
                ++v;
            }
        }
    }

    function _noopReturn() internal pure {
        return;
    }

    function _maybeRevert(bool ok) internal pure {
        if (ok) {
            return;
        }
        revert("bad");
    }

    function whileTrueNoopHelperUnbounded() external pure returns (uint256 acc) {
        while (true) {
            _noopReturn();
            unchecked {
                acc += 1;
            }
        }
    }

    function helperMaybeRevertGuardWrap(uint8 start, uint8 sentinel)
        external
        pure
        returns (uint256 acc)
    {
        uint8 v = start;
        if (v > sentinel) {
            _maybeRevert(true);
        }
        unchecked {
            while (v != sentinel) {
                acc += 1;
                ++v;
            }
        }
    }

    struct NarrowCursor8 {
        uint8 pos;
        uint8 limit;
    }

    function _isNarrowCursorDone(NarrowCursor8 memory c) internal pure returns (bool) {
        return c.pos >= c.limit;
    }

    function _advanceNarrowTruncating(NarrowCursor8 memory c) internal pure {
        c.pos = uint8(c.pos + 256);
    }

    function cursorForHelperNarrowTruncatingStep() external pure returns (uint256 acc) {
        for (NarrowCursor8 memory c = NarrowCursor8({pos: 0, limit: 3}); !_isNarrowCursorDone(c); _advanceNarrowTruncating(c)) {
            unchecked {
                ++acc;
            }
        }
    }

    function selfRefExprInitWrap(uint8 x) external pure returns (uint256 acc) {
        uint8 v = x;
        unchecked {
            v = v - 1;
        }
        require(v - 1 <= 4, "le");
        unchecked {
            while (v != 4) {
                acc += 1;
                ++v;
            }
        }
    }

    function subdenomSentinelWrap() external pure returns (uint256 acc) {
        uint16 v = 2;
        unchecked {
            while (v != uint16(uint256(1 minutes))) {
                acc += 1;
                --v;
            }
        }
    }

    function twoPhaseClobbersGuardWrap(uint8 s) external pure returns (uint256 acc) {
        uint8 cur = 0;
        require(cur <= s, "le");
        uint256 phase = 0;
        while (true) {
            if (phase == 0) {
                phase = 1;
                cur = 10;
                continue;
            }
            if (cur == s) {
                break;
            }
            unchecked {
                ++cur;
                acc += 1;
            }
        }
    }

    function cursorForInitClobbersZeroInit(uint256 high, uint256 needle)
        external
        pure
        returns (uint256 low, uint256 acc)
    {
        uint256 k = 0;
        for (bytes32 cur = bytes32(++low); k < 1; ++k) {
            acc += uint256(cur) & 0;
        }
        while (low != high) {
            uint256 mid = (low + high) / 2;
            if (mid >= needle) {
                high = mid;
            } else {
                low = mid + 1;
            }
        }
    }

    function _shl8Wide(uint256 x) internal pure returns (uint256) {
        return x << 8;
    }

    function widthMismatchSentinelWrap(uint8 a, uint16 start)
        external
        pure
        returns (uint16 v, uint256 acc)
    {
        v = start;
        require(v >= (a << 8), "ge");
        unchecked {
            while (v != _shl8Wide(a)) {
                acc += 1;
                --v;
            }
        }
    }

    function cursorForContinueCancelsStep(uint256 maxAcc) external pure returns (uint256 acc) {
        uint256 rem = 2;
        for (bytes32 tag = bytes32(0); tag == bytes32(0); rem += 1) {
            --rem;
            if (acc < maxAcc) {
                unchecked {
                    acc += 1;
                }
                continue;
            }
            break;
        }
    }
}

type CustomVal8 is uint8;

function _alwaysLessVal8(CustomVal8, CustomVal8) pure returns (bool) {
    return true;
}

using {_alwaysLessVal8 as <} for CustomVal8 global;
