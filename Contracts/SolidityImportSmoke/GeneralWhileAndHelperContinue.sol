// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

library RangeCursorLib {
    struct RangeCursor {
        uint256 pos;
        uint256 limit;
    }

    function make(uint256 startPos, uint256 limit) internal pure returns (RangeCursor memory) {
        return RangeCursor({pos: startPos, limit: limit});
    }

    function isExhausted(RangeCursor memory c) internal pure returns (bool) {
        return c.pos >= c.limit;
    }

    function advance(RangeCursor memory c) internal pure {
        unchecked {
            ++c.pos;
        }
    }
}

contract GeneralWhileAndHelperContinue {
    using RangeCursorLib for RangeCursorLib.RangeCursor;

    address internal constant SENTINEL_ITEM = address(0x1);

    mapping(address => address) private nextItem;
    uint256 private itemCount;
    uint256 private lastDigest;

    function seedItems(address[] calldata items) external {
        address prev = SENTINEL_ITEM;
        for (uint256 i = 0; i < items.length; i++) {
            nextItem[prev] = items[i];
            prev = items[i];
        }
        nextItem[prev] = SENTINEL_ITEM;
        itemCount = items.length;
    }

    function setRawLink(address fromAddr, address toAddr, uint256 countOverride) external {
        nextItem[fromAddr] = toAddr;
        itemCount = countOverride;
    }

    function sentinelDecrement(uint256 start, uint256 sentinel) external pure returns (uint256 acc) {
        uint256 v = start;
        while (v != sentinel) {
            acc = acc * 13 + v;
            --v;
        }
    }

    function sentinelIncrementGuarded(uint256 start, uint256 sentinel) external pure returns (uint256 acc) {
        require(start <= sentinel, "start above sentinel");
        uint256 v = start;
        while (sentinel != v) {
            acc = acc * 7 + (v + 1);
            ++v;
        }
    }

    function collectBoundedItems(uint256 cap, address skipAddr) external view returns (uint256 acc, uint256 written) {
        address[] memory buf = new address[](cap);
        uint256 idx = 0;
        address cur = nextItem[SENTINEL_ITEM];
        while (cur != SENTINEL_ITEM && cur != address(0)) {
            buf[idx] = cur;
            address fetched = cur;
            cur = nextItem[cur];
            idx++;
            if (fetched == skipAddr) {
                continue;
            }
            acc = acc * 257 + uint256(uint160(fetched));
        }
        written = idx;
    }

    function relationalCompoundBound(uint256 height, uint256 shorterHeight)
        external
        pure
        returns (uint256 steps, uint256 finalHeight)
    {
        uint256 h = height;
        while (h > shorterHeight + 1) {
            steps += h;
            --h;
        }
        finalHeight = h;
    }

    function _readAt(uint256[] memory words, uint256 idx) internal pure returns (uint256) {
        return words[idx];
    }

    function stackPopPreDec(uint256[] memory words, uint256 count, uint256 skipWord)
        external
        pure
        returns (uint256 acc)
    {
        uint256 depth = count;
        while (depth > 0) {
            uint256 w = _readAt(words, --depth);
            if (w == skipWord) {
                continue;
            }
            acc = acc * 100 + w * 10 + depth;
        }
    }

    function stackPopPostDec(uint256[] memory words, uint256 count, uint256 stopWord)
        external
        pure
        returns (uint256 acc)
    {
        uint256 depth = count;
        while (depth > 0) {
            uint256 prevDepth = depth--;
            uint256 w = _readAt(words, prevDepth - 1);
            if (w == stopWord) {
                break;
            }
            acc = acc * 100 + w * 10 + depth;
        }
    }

    function rootForAndWhileContinue(uint256 n, uint256 skipFor, uint256 skipWhile)
        external
        returns (uint256 total)
    {
        uint256 forAcc = 0;
        for (uint256 i = 0; i < n; i++) {
            if (i == skipFor) {
                continue;
            }
            forAcc += i + 10;
        }
        uint256 w = n;
        uint256 whileAcc = 0;
        while (w > 0) {
            uint256 cur = w--;
            if (cur == skipWhile) {
                continue;
            }
            whileAcc += cur * 3;
        }
        total = forAcc * 1000 + whileAcc;
        lastDigest = total;
    }

    function _helperWhileAllJumps(uint256 depth, uint256 skipAt, uint256 breakAt, uint256 retAt)
        internal
        pure
        returns (uint256)
    {
        uint256 acc = 0;
        while (depth > 0) {
            uint256 cur = --depth;
            if (cur == skipAt) {
                continue;
            }
            if (cur == retAt) {
                return acc + 50000 + cur;
            }
            if (cur == breakAt) {
                break;
            }
            acc += cur + 1;
        }
        return acc;
    }

    function _helperForAllJumps(uint256 n, uint256 skipAt, uint256 breakAt, uint256 retAt)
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
                return acc + 80000 + i;
            }
            if (i == breakAt) {
                break;
            }
            acc += i + 2;
        }
        return acc;
    }

    function helperAllJumps(uint256 depth, uint256 skipAt, uint256 breakAt, uint256 retAt)
        external
        pure
        returns (uint256 wRes, uint256 fRes)
    {
        wRes = _helperWhileAllJumps(depth, skipAt, breakAt, retAt);
        fRes = _helperForAllJumps(depth, skipAt, breakAt, retAt);
    }

    function _runPhaseMachine(
        uint256 start,
        uint256 step,
        uint256 target,
        uint256 skipVal,
        uint256 earlyRet
    ) internal pure returns (uint256) {
        require(step > 0, "zero step");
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
                    return acc + 9000 + cur;
                }
                if (cur >= target) {
                    break;
                }
                if (cur == skipVal) {
                    continue;
                }
            }
            acc += cur + 1;
        }
        return acc;
    }

    function whileTruePhaseMachine(
        uint256 start,
        uint256 step,
        uint256 target,
        uint256 skipVal,
        uint256 earlyRet
    ) external pure returns (uint256) {
        return _runPhaseMachine(start, step, target, skipVal, earlyRet);
    }

    function _walkBidirectional(uint256 start, uint256 initCoord, uint256 earlyStop)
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
            if (coord == earlyStop) {
                return acc + 7000 + coord;
            }
            coord = goDown ? coord - 1 : coord + 1;
            acc = acc * 11 + (coord + 1);
        }
        return acc;
    }

    function whileTrueBidirectional(uint256 start, uint256 initCoord, uint256 earlyStop)
        external
        pure
        returns (uint256)
    {
        return _walkBidirectional(start, initCoord, earlyStop);
    }

    function negatedHelperAndCursorFor(uint256 limit, uint256 skipPos, uint256 stopPos)
        external
        pure
        returns (uint256 whileAcc, uint256 forAcc)
    {
        RangeCursorLib.RangeCursor memory cw = RangeCursorLib.make(0, limit);
        while (!cw.isExhausted()) {
            uint256 p = cw.pos;
            cw.advance();
            if (p == skipPos) {
                continue;
            }
            whileAcc += p + 1;
        }
        for (RangeCursorLib.RangeCursor memory cf = RangeCursorLib.make(0, limit); !cf.isExhausted(); cf.advance()) {
            if (cf.pos == skipPos) {
                continue;
            }
            if (cf.pos == stopPos) {
                break;
            }
            forAcc += cf.pos + 1;
        }
    }
}
