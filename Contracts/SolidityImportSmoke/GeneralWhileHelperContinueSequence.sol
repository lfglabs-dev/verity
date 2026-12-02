// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

contract GeneralWhileHelperContinueFixture {
    struct StepCursor {
        uint256 pos;
        uint256 endPos;
    }

    event LoopRecorded(bytes32 indexed tag, uint256 acc, uint256 stepCounter);

    address internal constant SENTINEL_ADDR = address(0x1);

    mapping(address => address) private nextNode;
    uint256 private digest;
    uint256 private stepCounter;

    function _isZeroDepth(uint256 d) internal pure returns (bool) {
        return d == 0;
    }

    function _cursorDone(StepCursor memory c) internal pure returns (bool) {
        return c.pos >= c.endPos;
    }

    function _cursorStep(StepCursor memory c) internal pure {
        unchecked {
            ++c.pos;
        }
    }

    function _readWord(uint256[] memory buf, uint256 idx) internal pure returns (uint256) {
        return buf[idx];
    }

    function seedChain(address[] calldata items) external returns (uint256 count) {
        address prev = SENTINEL_ADDR;
        for (uint256 i = 0; i < items.length; i++) {
            nextNode[prev] = items[i];
            prev = items[i];
        }
        nextNode[prev] = SENTINEL_ADDR;
        stepCounter += 1;
        count = items.length;
    }

    function setRawLink(address fromAddr, address toAddr) external {
        nextNode[fromAddr] = toAddr;
        stepCounter += 1;
    }

    function walkChainBounded(uint256 cap, address skipAddr) external returns (uint256 acc, uint256 count) {
        address[] memory outBuf = new address[](cap);
        uint256 idx = 0;
        address cur = nextNode[SENTINEL_ADDR];
        while (cur != SENTINEL_ADDR && cur != address(0)) {
            outBuf[idx] = cur;
            address seen = cur;
            cur = nextNode[cur];
            idx++;
            if (seen == skipAddr) {
                continue;
            }
            unchecked {
                acc = acc * 257 + uint256(uint160(seen));
            }
        }
        count = idx;
        unchecked {
            digest = digest * 31 + acc + count;
            stepCounter += 1;
        }
        emit LoopRecorded(bytes32("chain"), acc, stepCounter);
    }

    function sentinelStep(uint256 start, uint256 sentinel, bool increasing) external returns (uint256 acc) {
        uint256 v = start;
        if (increasing) {
            require(start <= sentinel, "range");
            while (sentinel != v) {
                unchecked {
                    acc = acc * 7 + v + 1;
                }
                ++v;
            }
        } else {
            while (v != sentinel) {
                unchecked {
                    acc = acc * 13 + v + 1;
                }
                --v;
            }
        }
        unchecked {
            digest = digest * 31 + acc;
            stepCounter += 1;
        }
        emit LoopRecorded(bytes32("sentinel"), acc, stepCounter);
    }

    function relationalHeightWalk(uint256 height, uint256 shorterHeight, uint256 skipHeight)
        external
        returns (uint256 acc, uint256 finalHeight)
    {
        uint256 h = height;
        while (h > shorterHeight + 1) {
            --h;
            if (h == skipHeight) {
                continue;
            }
            unchecked {
                acc = acc * 17 + h + 1;
            }
        }
        finalHeight = h;
        unchecked {
            digest = digest * 31 + acc + finalHeight;
            stepCounter += 1;
        }
    }

    function popWordsPreAndPost(
        uint256[] calldata words,
        uint256 takeCount,
        uint256 skipVal,
        uint256 stopVal
    ) external returns (uint256 preAcc, uint256 postAcc) {
        uint256[] memory buf = new uint256[](words.length);
        for (uint256 i = 0; i < words.length; i++) {
            buf[i] = words[i];
        }
        uint256 d1 = takeCount;
        while (d1 > 0) {
            uint256 w = _readWord(buf, --d1);
            if (w == skipVal) {
                continue;
            }
            unchecked {
                preAcc = preAcc * 131 + w * 10 + d1 + 1;
            }
        }
        uint256 d2 = takeCount;
        while (d2 > 0) {
            uint256 oldD = d2--;
            uint256 w2 = _readWord(buf, oldD - 1);
            if (w2 == stopVal) {
                break;
            }
            unchecked {
                postAcc = postAcc * 137 + w2 * 10 + d2 + 1;
            }
        }
        unchecked {
            digest = digest * 31 + preAcc + postAcc;
            stepCounter += 1;
        }
        emit LoopRecorded(bytes32("pop"), preAcc ^ postAcc, stepCounter);
    }

    function _helperWhileTriple(uint256 depth, uint256 skipAt, uint256 breakAt, uint256 retAt)
        internal
        pure
        returns (uint256)
    {
        uint256 acc = 0;
        while (!_isZeroDepth(depth)) {
            uint256 cur = --depth;
            if (cur == skipAt) {
                continue;
            }
            if (cur == retAt) {
                unchecked {
                    return acc + 50000 + cur;
                }
            }
            if (cur == breakAt) {
                break;
            }
            unchecked {
                acc = acc * 19 + cur + 1;
            }
        }
        return acc;
    }

    function _helperForTriple(uint256 n, uint256 skipAt, uint256 breakAt, uint256 retAt)
        internal
        pure
        returns (uint256)
    {
        uint256 acc = 0;
        for (uint256 i = 0; i < n; i++) {
            if (i == skipAt) {
                continue;
            }
            if (i == retAt) {
                unchecked {
                    return acc + 80000 + i;
                }
            }
            if (i == breakAt) {
                break;
            }
            unchecked {
                acc = acc * 23 + i + 2;
            }
        }
        return acc;
    }

    function helperAndRootJumps(uint256 n, uint256 skipAt, uint256 breakAt, uint256 retAt)
        external
        returns (uint256 wRes, uint256 fRes, uint256 rootRes)
    {
        wRes = _helperWhileTriple(n, skipAt, breakAt, retAt);
        fRes = _helperForTriple(n, skipAt, breakAt, retAt);
        uint256 rLimit = n % 12;
        for (uint256 i = 0; i < rLimit; i++) {
            if (i == (skipAt % 12)) {
                continue;
            }
            unchecked {
                rootRes += i + 3;
            }
        }
        uint256 rw = rLimit;
        while (rw > 0) {
            uint256 cur = rw--;
            if (cur == (skipAt % 12)) {
                continue;
            }
            unchecked {
                rootRes = rootRes * 5 + cur;
            }
        }
        unchecked {
            digest = digest * 31 + wRes + fRes + rootRes;
            stepCounter += 1;
        }
    }

    function _phaseScan(
        uint256 start,
        uint256 step,
        uint256 target,
        uint256 skipVal,
        uint256 earlyRet
    ) internal pure returns (uint256) {
        require(step > 0, "step");
        uint256 phase = 0;
        uint256 cur = 0;
        uint256 acc = 0;
        while (true) {
            if (phase == 0) {
                if (start >= target) {
                    break;
                }
                phase = 1;
                cur = start;
            } else {
                cur += step;
                if (cur == earlyRet) {
                    unchecked {
                        return acc + 9000 + cur;
                    }
                }
                if (cur >= target) {
                    break;
                }
                if (cur == skipVal) {
                    continue;
                }
            }
            unchecked {
                acc = acc * 29 + cur + 1;
            }
        }
        return acc;
    }

    function _bidirScan(uint256 start, uint256 initCoord, uint256 stopCoord)
        internal
        pure
        returns (uint256)
    {
        bool goDown = initCoord > start;
        uint256 coord = initCoord;
        uint256 acc = 0;
        while (true) {
            if (coord == start) {
                break;
            }
            if (coord == stopCoord) {
                unchecked {
                    return acc + 7000 + coord;
                }
            }
            coord = goDown ? coord - 1 : coord + 1;
            unchecked {
                acc = acc * 11 + coord + 1;
            }
        }
        return acc;
    }

    function stateMachineBidirAndCursorFor(
        uint256 start,
        uint256 step,
        uint256 target,
        uint256 initCoord,
        uint256 skipVal,
        uint256 earlyRet
    ) external returns (uint256 pRes, uint256 bRes, uint256 cRes) {
        pRes = _phaseScan(start, step, target, skipVal, earlyRet);
        bRes = _bidirScan(start, initCoord, earlyRet);
        uint256 cLim = target % 10;
        for (StepCursor memory c = StepCursor({pos: 0, endPos: cLim}); !_cursorDone(c); _cursorStep(c)) {
            if (c.pos == (skipVal % 10)) {
                continue;
            }
            if (c.pos == (earlyRet % 10)) {
                break;
            }
            unchecked {
                cRes = cRes * 7 + c.pos + 1;
            }
        }
        unchecked {
            digest = digest * 31 + pRes + bRes + cRes;
            stepCounter += 1;
        }
    }

    function shortCircuitAndEqStepEdges(uint256 mode, bool enabled, uint256 a, uint256 b)
        external
        returns (uint256 acc, uint256 outVal)
    {
        if (mode == 0) {
            uint256 h = a;
            while (enabled && h > b + 1) {
                --h;
                unchecked {
                    acc = acc * 13 + h + 1;
                }
            }
            outVal = h;
        } else if (mode == 1) {
            uint256 v = a;
            while (enabled && v != b + 1) {
                --v;
                unchecked {
                    acc = acc * 17 + v + 1;
                }
            }
            outVal = v;
        } else if (mode == 2) {
            uint256 cur = a;
            while (true) {
                --cur;
                if (cur == b) {
                    break;
                }
                unchecked {
                    acc = acc * 19 + cur + 1;
                }
            }
            outVal = cur;
        } else if (mode == 3) {
            uint8 cur8 = uint8(a);
            uint8 tgt8 = uint8(b);
            while (true) {
                cur8 += 1;
                if (cur8 == tgt8) {
                    break;
                }
                unchecked {
                    acc = acc * 7 + uint256(cur8);
                }
            }
            outVal = uint256(cur8);
        } else if (mode == 4) {
            uint8 coord8 = uint8(a);
            uint8 start8 = uint8(b);
            bool goDown8 = coord8 > start8;
            while (true) {
                if (coord8 == start8) {
                    break;
                }
                coord8 = goDown8 ? coord8 - 1 : coord8 + 1;
                unchecked {
                    acc = acc * 11 + uint256(coord8) + 1;
                }
            }
            outVal = uint256(coord8);
        } else if (mode == 5) {
            uint8 step8;
            assembly ("memory-safe") {
                step8 := a
            }
            require(step8 > 0, "step");
            uint256 cur = 0;
            while (cur < b) {
                cur += step8;
                unchecked {
                    acc += 1;
                }
            }
            outVal = cur;
        } else {
            uint8 phase8;
            assembly ("memory-safe") {
                phase8 := a
            }
            require(phase8 == 0, "phase0");
            uint16 cur16 = 50;
            uint16 target16 = uint16(b);
            require(2 <= target16, "range");
            unchecked {
                while (true) {
                    if (phase8 == 0) {
                        phase8 = 1;
                        cur16 = 2;
                    } else {
                        if (cur16 == target16) {
                            break;
                        }
                        cur16 += 1;
                        acc += 1;
                    }
                }
            }
            outVal = uint256(cur16);
        }
        unchecked {
            digest = digest * 31 + acc + outVal;
            stepCounter += 1;
        }
    }

    function readState() external view returns (uint256, uint256) {
        return (digest, stepCounter);
    }
}
