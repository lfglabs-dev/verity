// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

contract MutableNestedMemoryStructsExample {
    enum Phase {
        Idle,
        Active,
        Halted
    }

    error GuardHalted(uint256 code);
    error SpanDelta(uint256 before, uint256 after_);
    event SpanLogged(uint256 indexed before, uint256 after_, bytes tag);

    struct PairCfg {
        uint256 alpha;
        uint128 beta;
    }

    struct SignedVec {
        uint256 mag;
        int256 delta;
        int128 tilt;
        bool ready;
        Phase phase;
    }

    struct SpanBounds {
        uint256 originA;
        int256 originB;
    }

    struct FrameContext {
        PairCfg cfg;
        uint256 flags;
    }

    struct StepOutcome {
        uint256 acc;
        SignedVec primary;
        SignedVec secondary;
    }

    struct SingleOuter {
        PairCfg sub;
    }

    struct DeepFrame {
        SingleOuter mid;
        uint256 mark;
    }

    struct BytesBox {
        uint256 alpha;
        bytes tag;
    }

    struct ArrayEntry {
        uint256[2] fixedArr;
        uint256[] dynArr;
    }

    uint256 public storedTotal;
    int256 public storedSigned;
    uint256 public storedFlags;
    uint256 public stepCount;
    mapping(uint256 => ArrayEntry) private entryMap;
    mapping(uint256 => uint256[2]) private fixedMatrix;

    function _panicCode(uint256 code) internal pure {
        assembly ("memory-safe") {
            mstore(0x00, 0x4e487b71)
            mstore(0x20, code)
            revert(0x1c, 0x24)
        }
    }

    function _computeCoords(uint256 seed) private pure returns (uint256, int256) {
        uint256 a = (seed % 97) + 3;
        int256 b = int256(seed % 53) - 25;
        return (a, b);
    }

    function _populateSpan(SpanBounds memory span, uint256 seed) private pure {
        (span.originA, span.originB) = _computeCoords(seed);
    }

    function _swapSpanAbs(SpanBounds memory span) private pure {
        uint256 magB = span.originB >= 0 ? uint256(span.originB) : uint256(-span.originB);
        (span.originA, span.originB) = (magB, int256(span.originA));
    }

    function _swapPairCfg(PairCfg memory cfg) private pure {
        (cfg.alpha, cfg.beta) = (uint256(cfg.beta), uint128(cfg.alpha % 65536));
    }

    function _doubleAliasSpan(SpanBounds memory left, SpanBounds memory right) private pure {
        left.originA += 7;
        right.originA += 11;
        left.originB -= 4;
        right.originB *= 2;
        (left.originA, right.originA) = (left.originA + 3, right.originA + 99);
    }

    function _bumpSpanAndRead(SpanBounds memory span, uint256 by) private pure returns (uint256) {
        span.originA += by;
        span.originB -= int256(by);
        return span.originA;
    }

    function _readAndBumpSpan(SpanBounds memory span, uint256 by)
        private
        pure
        returns (uint256, uint256)
    {
        return (span.originA, _bumpSpanAndRead(span, by));
    }

    function _rebindSingleSub(SingleOuter memory mid, uint256 nextAlpha) private pure {
        mid.sub = PairCfg(nextAlpha, 3);
    }

    function _aliasBytesBoxTuple(
        BytesBox memory left,
        BytesBox memory right,
        uint256 first,
        uint256 second
    ) private pure {
        (left.alpha, right.alpha) = (first, second);
    }

    function _sumBelowOrigin(SpanBounds memory span) private pure returns (uint256 acc) {
        uint256 i = 0;
        while (i < span.originA) {
            acc += i + 1;
            i += 1;
        }
    }

    function _combineOrdered(uint256 first, uint256 second) private pure returns (uint256) {
        return first * 256 + second;
    }

    function _markFlags(FrameContext memory ctx, uint256 mask) private pure {
        ctx.flags |= mask;
        ctx.flags += 1;
    }

    function _tuneCfg(PairCfg memory cfg, uint256 addAlpha, uint128 maskBeta) private pure {
        cfg.alpha += addAlpha;
        cfg.beta |= maskBeta;
    }

    function openFrame(PairCfg memory cfg) internal pure returns (FrameContext memory ctx) {
        ctx.cfg = cfg;
        ctx.flags = 1;
    }

    function _openFrameWithTag(PairCfg memory cfg, uint256 tag)
        private
        pure
        returns (FrameContext memory ctx, uint256 outTag)
    {
        ctx.cfg = cfg;
        ctx.flags = tag & 0xff;
        outTag = tag + 1;
    }

    function _buildSignedOutcome(uint256 base, int128 tiltSeed)
        private
        pure
        returns (StepOutcome memory)
    {
        StepOutcome memory out;
        out.acc = base + 5;
        out.primary.mag = base * 2;
        out.primary.delta = -int256(base + 1);
        out.primary.tilt = tiltSeed;
        out.primary.ready = (base & 1) == 0;
        out.primary.phase = Phase(base % 3);
        return out;
    }

    function _accumulateVec(SignedVec memory vec, uint256 addMag, int128 addTilt) private pure {
        vec.mag += addMag;
        vec.delta += int256(addTilt);
        vec.tilt += addTilt;
        vec.ready = !vec.ready;
    }

    function _mutateSpanCopy(SpanBounds memory copySpan, uint256 extra)
        private
        pure
        returns (uint256)
    {
        copySpan.originA += extra;
        copySpan.originB -= int256(extra);
        return copySpan.originA;
    }

    function _guardedModify(uint256 a, uint256 b, bool flag) private pure returns (bool) {
        if (flag) {
            unchecked {
                if (a + b > 100) {
                    _panicCode(0x11);
                }
            }
        }
        return true;
    }

    function _deepNestedGuard(uint256 a, uint256 b, bool f1, bool f2)
        private
        pure
        returns (uint256)
    {
        if (f1) {
            if (f2) {
                unchecked {
                    {
                        if (a > b) {
                            revert GuardHalted(a - b);
                        }
                    }
                }
            }
        }
        return a + b + 10;
    }

    function _namedGuardResult(uint256 a, uint256 b, bool check)
        private
        pure
        returns (uint256 res)
    {
        res = a * 3 + b;
        if (check) {
            unchecked {
                if (a + b > 200) {
                    _panicCode(0x11);
                }
            }
        }
    }

    function applySpanAndFrame(uint256 seed, uint256 mask) external returns (uint256) {
        SpanBounds memory span;
        _populateSpan(span, seed);
        _swapSpanAbs(span);

        PairCfg memory localCfg = PairCfg((seed % 61) + 2, uint128((seed >> 4) & 0x3f));
        FrameContext memory ctx = openFrame(localCfg);
        _markFlags(ctx, mask & 0xffff);

        PairCfg memory swappedCfg = PairCfg((seed % 43) + 5, uint128((seed >> 2) & 0x7f));
        _swapPairCfg(swappedCfg);

        uint256 ordered = _combineOrdered(span.originA, _bumpSpanAndRead(span, 5));
        uint256 summary = ordered + ctx.cfg.alpha + uint256(localCfg.beta) +
            swappedCfg.alpha + uint256(swappedCfg.beta);
        storedTotal = (storedTotal % 1_000_000) + summary;
        storedSigned = span.originB;
        storedFlags = ctx.flags;
        stepCount += 1;
        return storedTotal;
    }

    function applyZeroedOutcome(uint256 base, int128 tiltSeed, uint256 mode)
        external
        returns (int256)
    {
        StepOutcome memory zeroed;
        int256 initCheck = zeroed.primary.delta + int256(zeroed.secondary.tilt) +
            int256(zeroed.acc) + (zeroed.primary.ready ? int256(1) : int256(0)) +
            int256(uint256(zeroed.secondary.phase));

        _accumulateVec(zeroed.primary, (base % 40) + 1, tiltSeed);
        StepOutcome memory built = _buildSignedOutcome(base % 80, tiltSeed);
        if ((mode & 1) != 0) {
            _accumulateVec(built.secondary, 6, -3);
        }
        (FrameContext memory taggedCtx, uint256 nextTag) =
            _openWithTagWrapper(base % 31, mode & 0x7f);

        int256 combined = initCheck + zeroed.primary.delta + built.primary.delta +
            int256(built.secondary.tilt) + int256(taggedCtx.cfg.alpha + nextTag);
        storedSigned = combined;
        storedFlags = taggedCtx.flags + uint256(built.primary.phase);
        stepCount += 1;
        return combined;
    }

    function _openWithTagWrapper(uint256 a, uint256 tag)
        private
        pure
        returns (FrameContext memory, uint256)
    {
        return _openFrameWithTag(PairCfg(a, uint128(tag & 15)), tag);
    }

    function applyCalldataAndAlias(SpanBounds calldata cdSpan, uint256 extra)
        external
        returns (uint256)
    {
        uint256 copyOut = _mutateSpanCopy(cdSpan, extra % 500);
        SpanBounds memory d = SpanBounds(cdSpan.originA % 1000, cdSpan.originB % 1000);
        _doubleAliasSpan(d, d);
        FrameContext memory freshCtx = openFrame(PairCfg(extra % 29, uint128(extra & 7)));
        _tuneCfg(freshCtx.cfg, 9, 4);
        _markFlags(freshCtx, 2);
        uint256 untouchedOrig = cdSpan.originA % 10000;
        storedTotal = copyOut + d.originA + untouchedOrig +
            freshCtx.cfg.alpha + uint256(freshCtx.cfg.beta);
        storedSigned = d.originB + (cdSpan.originB % 10000);
        storedFlags = freshCtx.flags;
        stepCount += 1;
        return storedTotal;
    }

    function applyGuardedUpdate(uint256 a, uint256 b, uint256 flags)
        external
        returns (uint256)
    {
        bool ok = _guardedModify(a, b, (flags & 1) != 0);
        uint256 deep = _deepNestedGuard(a % 200, b % 200, (flags & 2) != 0, (flags & 4) != 0);
        uint256 named = _namedGuardResult(a % 150, b % 150, (flags & 8) != 0);
        uint256 next = (ok ? 1 : 0) + deep + named;
        storedTotal = next;
        stepCount += 1;
        return next;
    }

    function applyTupleAndAliasCorners(uint256 initAlpha, uint256 markBias, uint256 seed)
        external
        returns (uint256, uint256)
    {
        uint256 s = seed % 1000;
        BytesBox memory box = BytesBox(initAlpha % 1000, hex"01");
        (box.alpha, box.alpha) = (s + 7, s + 88);
        uint256 boxAcc = box.alpha;
        _aliasBytesBoxTuple(box, box, s + 11, s + 99);
        boxAcc += box.alpha;
        (box, box.alpha) = (BytesBox(s + 3, hex"02"), 99);
        boxAcc += box.alpha;
        (box.alpha, box) = (88, BytesBox(s + 5, hex"03"));
        boxAcc += box.alpha;

        SpanBounds memory span = SpanBounds(s + 10, int256(s) - 7);
        (uint256 preHelper, uint256 postHelper) = _readAndBumpSpan(span, 5);
        if (markBias == 9999) {
            revert SpanDelta(span.originA, _bumpSpanAndRead(span, 5));
        }
        emit SpanLogged(span.originA, _bumpSpanAndRead(span, 4), box.tag);

        DeepFrame memory deep = DeepFrame(SingleOuter(PairCfg(1, 2)), 7);
        _rebindSingleSub(deep.mid, (s % 50) + 4);

        SpanBounds memory loopSpan = SpanBounds((s % 4) + 1, 0);
        uint256 loopSum = _sumBelowOrigin(loopSpan);

        storedTotal = boxAcc + preHelper + postHelper +
            deep.mid.sub.alpha + uint256(deep.mid.sub.beta) + loopSum;
        storedFlags = (markBias & 0xffff) + deep.mark;
        stepCount += 1;
        return (span.originA, _bumpSpanAndRead(span, 3));
    }

    function readInlineSpanPair(uint256 x) external pure returns (uint256[2] memory) {
        uint256 base = x % 10_000;
        SpanBounds memory sArr = SpanBounds(base, 0);
        uint256[8] memory scratch;
        scratch[_bumpSpanAndRead(sArr, 2) % 4] = sArr.originA;
        scratch[_bumpSpanAndRead(sArr, 1) % 4] += sArr.originA;
        uint256 idxA = (base + 2) % 4;
        uint256 idxB = (base + 3) % 4;
        SpanBounds memory span = SpanBounds(scratch[idxA] + scratch[idxB], 0);
        return [span.originA, _bumpSpanAndRead(span, 3)];
    }

    function _bumpSpanZeroIdx(SpanBounds memory b) private pure returns (uint256) {
        b.originA += 1;
        return 0;
    }

    function _flipReadyAndCode(SignedVec memory v, bool nextReady) private pure returns (uint256) {
        v.ready = nextReady;
        return v.mag;
    }

    function applyMappedArrayOuterKeyCorners(uint256 k)
        external
        returns (uint256, uint256, uint256)
    {
        SignedVec memory reqPass = SignedVec(60, 0, 0, true, Phase.Idle);
        require(reqPass.ready, GuardHalted(_flipReadyAndCode(reqPass, false)));
        if (k == 9999) {
            SignedVec memory reqFail = SignedVec(60, 0, 0, false, Phase.Idle);
            require(reqFail.ready, GuardHalted(_flipReadyAndCode(reqFail, true)));
        }
        uint256 base = k % 1000;
        entryMap[base].fixedArr[0] = 111 + base;
        entryMap[base + 1].fixedArr[0] = 999 + base;
        if (entryMap[base].dynArr.length == 0) {
            entryMap[base].dynArr.push(222 + base);
        } else {
            entryMap[base].dynArr[0] = 222 + base;
        }
        if (entryMap[base + 1].dynArr.length == 0) {
            entryMap[base + 1].dynArr.push(888 + base);
        } else {
            entryMap[base + 1].dynArr[0] = 888 + base;
        }
        fixedMatrix[base][0] = 333 + base;
        fixedMatrix[base + 1][0] = 777 + base;

        SpanBounds memory b0 = SpanBounds(base, 0);
        uint256 x = entryMap[b0.originA].fixedArr[_bumpSpanZeroIdx(b0)];
        SpanBounds memory b1 = SpanBounds(base, 0);
        uint256 y = entryMap[b1.originA].dynArr[_bumpSpanZeroIdx(b1)];
        SpanBounds memory b2 = SpanBounds(base, 0);
        uint256 z = fixedMatrix[b2.originA][_bumpSpanZeroIdx(b2)];
        storedTotal = x + y + z + b0.originA + b1.originA + b2.originA;
        stepCount += 1;
        return (x, y, z);
    }

    function readSummary() external view returns (uint256, int256, uint256, uint256) {
        return (storedTotal, storedSigned, storedFlags, stepCount);
    }
}
