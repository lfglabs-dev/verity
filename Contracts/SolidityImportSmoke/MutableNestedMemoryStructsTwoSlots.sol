// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract MutableNestedMemoryStructsTwoSlots {
    struct PairCfg {
        uint256 a;
        uint128 b;
    }

    struct SignedVec {
        uint256 x;
        int256 y;
    }

    struct FrameCtx {
        PairCfg cfg;
        uint256 flags;
    }

    struct BatchOutcome {
        uint256 paid;
        SignedVec run;
        SignedVec own;
    }

    uint256 private slot0;
    uint256 private extraSlot;

    function _panic(uint256 code) internal pure {
        assembly ("memory-safe") {
            mstore(0x00, 0x4e487b71)
            mstore(0x20, code)
            revert(0x1c, 0x24)
        }
    }

    function _coords(uint256 seed) private pure returns (uint256, uint128) {
        return ((seed % 50) + 1, uint128((seed % 19) + 2));
    }

    function _fillCfg(PairCfg memory cfg, uint256 seed) private pure {
        (cfg.a, cfg.b) = _coords(seed);
    }

    function _markFlags(FrameCtx memory ctx, uint256 mask) private pure {
        ctx.flags |= mask;
    }

    function openContext(PairCfg memory cfg) internal pure returns (FrameCtx memory ctx) {
        ctx.cfg = cfg;
    }

    function _modifyGuard(uint256 a, uint256 b, bool flag) private pure returns (bool) {
        if (flag) {
            unchecked {
                if (a + b > 100) {
                    _panic(0x11);
                }
            }
        }
        return true;
    }

    function runStructOps(uint256 x) external returns (uint256) {
        PairCfg memory cfg;
        _fillCfg(cfg, x);
        FrameCtx memory ctx = openContext(cfg);
        _markFlags(ctx, x & 0xff);
        BatchOutcome memory res;
        res.run.x = ctx.cfg.a + uint256(ctx.cfg.b);
        res.run.y = -int256(x % 17);
        uint256 sum = res.paid + res.run.x + res.own.x + ctx.flags + uint256(-res.run.y);
        slot0 = sum;
        return sum;
    }

    function runNestedGuard(uint256 a, uint256 b, bool flag) external returns (uint256) {
        bool ok = _modifyGuard(a, b, flag);
        slot0 = ok ? a + 1 : 0;
        return slot0;
    }
}
