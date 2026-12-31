// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
/// Bounded `while (true)` and `while (lo <= hi)` interval-narrowing search loops.
contract IntervalSearchFixture {
    event SearchStep(uint256 indexed mid, uint256 steps);
    uint256 private digest; uint256 private steps;
    function _helperGeSearch(uint256 lo, uint256 hi, uint256 target, uint256 skip) internal pure returns (uint256) {
        uint256 mid;
        while (true) {
            mid = lo + ((hi - lo) >> 1);
            if (mid == target) return mid + 1000;
            if (lo >= hi) break;
            if (mid == skip) { lo = mid + 1; continue; }
            if (mid > target) hi = mid; else lo = mid + 1;
        } return mid;
    }
    function guardedMidSearch(uint8 lo, uint8 hi, uint8 skip, uint8 target, uint8 fail) external returns (uint256) {
        uint8 mid; uint256 trace;
        while (true) {
            mid = (lo + hi) / 2;
            if (mid <= lo || mid >= hi) break;
            trace = trace * 256 + mid;
            if (mid == skip) { lo = mid + 1; continue; }
            if (mid == 255 - skip) { hi = mid - 1; continue; }
            require(mid != fail, "hit");
            steps += 1; emit SearchStep(mid, steps);
            if (mid == target) break;
            if (mid > target) hi = mid - 1; else lo = mid + 1;
        }
        digest = digest * 31 + trace + mid; return trace * 256 + mid;
    }
    function rangeSearch8(uint8 lo, uint8 hi, uint8 target, uint8 skip) external returns (uint256) {
        uint256 iters = 0; uint8 last = 0;
        while (true) {
            iters += 1; if (lo > hi) break;
            uint8 mid = lo + (hi - lo) / 2; last = mid;
            if (mid == skip) { hi = mid - 1; continue; }
            if (mid == target) break;
            if (mid > target) hi = mid - 1; else lo = mid + 1;
        } steps += iters; digest = digest * 17 + last; return iters * 256 + last;
    }
    function uncheckedBitwiseSearch(uint8 lo, uint8 hi, uint8 target) external returns (uint256) {
        uint256 iters = 0; uint8 mid;
        while (true) {
            iters += 1; unchecked { mid = (lo & hi) + ((lo ^ hi) >> 1); }
            if (mid <= lo || mid >= hi) break;
            if (mid == target) break;
            unchecked { if (mid > target) hi = mid; else lo = mid; }
        } steps += iters; digest = digest * 13 + mid; return iters * 256 + mid;
    }
    function helperAndWideSearch(uint256 lo, uint256 hi, uint256 target, uint256 skip) external returns (uint256 a, uint256 b) {
        a = _helperGeSearch(lo, hi, target, skip); uint256 l = lo; uint256 r = hi;
        while (l <= r) {
            uint256 mid = (l + r) >> 1;
            if (mid == skip) { l = mid + 1; continue; }
            if (mid == target) return (a, mid + 1);
            if (mid > target) { if (mid == 0) break; r = mid - 1; } else { l = mid + 1; }
        } steps += 1; digest = digest * 7 + a; b = l;
    }
    function mixedLowMidSearch(uint8 lo, uint8 hi, uint8 target) external returns (uint256) {
        uint256 iters = 0; uint8 m;
        while (lo < hi) { m = (lo & hi) + ((lo ^ hi) >> 1); iters += 1;
            if (lo < m) { if (m > target) hi = m; else lo = m; } else { if (target % 2 == 0) hi = m; else lo = m + 1; } }
        steps += iters; digest = digest * 19 + lo; return iters * 256 + lo; }
    function innerExitCondSearch(uint8 lo, uint8 hi, uint8 target) external returns (uint256) {
        uint256 iters = 0;
        while (lo < hi) { uint8 m = (lo & hi) + ((lo ^ hi) >> 1); iters += 1;
            if (m <= lo) { steps += iters; digest = digest * 23 + m; return iters * 256 + m; }
            if (m > target) hi = m; else lo = m; }
        steps += iters; digest = digest * 23 + lo; return iters * 256 + lo; }
    /// `v` may start below `s` and wrap past zero, so only `i` and `t` bound the loop.
    function wrappingTargetWalk(uint256 v, uint256 s, uint256 t) external returns (uint256) {
        uint256 i = 0;
        unchecked { while (v != s) { if (i == t) break; ++i; v--; } }
        steps += i; digest = digest * 29 + i; return v; }
    function readState() external view returns (uint256, uint256) { return (digest, steps); }
}
